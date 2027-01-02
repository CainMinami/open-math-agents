import OMAStatements.S_mo_424284_c2

/-!
本文件前半部分采用 Jan Hubička 的 Lean 库 DensityHalesJewett 0.1.0，
对应 Jan Hubička、Matěj Konečný 和 Stevo Todorčević 的论文
“A proof of the density Hales–Jewett theorem”, arXiv:2612.40705。
https://github.com/janhubicka/lean-density-hales-jewett/tree/a7d4063edf08a38c14c5c45460ce25e446874b4b
源代码按 Apache License 2.0 授权，见仓库 LICENSE。
以下将所需模块合并，调整导入、局部实例名、证明资源限制及 Mathlib 兼容性。
后半部分用随机仿射映射把密度定理转化为原题的加权平均下界。
-/

/- Geometry.lean -/
/-! Geometry of the short density Hales–Jewett proof. We use mathlib's
`Combinatorics.Line` and `Combinatorics.Subspace`, not its Ramsey results.
The added letter is `none : Option α`. Coordinate types may be arbitrary. -/

namespace DensityHalesJewett
open Combinatorics

abbrev Word (α ι : Type*) := ι → α

def LineFree (A : Set (Word α ι)) : Prop :=
  ∀ L : Line α ι, ¬ ∀ a, L a ∈ A

set_option maxHeartbeats 1600000 in
/-- The letter identification fixing the old alphabet (the manuscript map φₐ on letters). -/
def collapse (a : Option α) (x : Option α) : Option α := x.or a

def collapseWord (a : Option α) (x : Word (Option α) ι) : Word (Option α) ι :=
  fun i => collapse a (x i)

set_option maxHeartbeats 1600000 in
@[simp] theorem collapse_none (x : Option α) : collapse none x = x := by
  cases x <;> rfl

set_option maxHeartbeats 1600000 in
@[simp] theorem collapse_some (a : Option α) (x : α) : collapse a (some x) = some x := rfl

set_option maxHeartbeats 1600000 in
@[simp] theorem collapse_at_none (a : Option α) : collapse a none = a := rfl

set_option maxHeartbeats 1600000 in
@[simp] theorem collapse_id (a : Option α) (x : Option α) :
    collapse a (collapse a x) = collapse a x := by
  cases x <;> cases a <;> rfl

set_option maxHeartbeats 1600000 in
@[simp] theorem collapseWord_none (x : Word (Option α) ι) : collapseWord none x = x := by
  funext i; exact collapse_none (x i)

set_option maxHeartbeats 1600000 in
/-- Definition 3.1: (α, β)-insensitive sets, abbreviated β-insensitive. -/
def Insensitive (β : α) (D : Set (Word (Option α) ι)) : Prop :=
  ∀ x y, collapseWord (some β) x = collapseWord (some β) y → (x ∈ D ↔ y ∈ D)

set_option maxHeartbeats 1600000 in
theorem insensitive_preimage (β : α) (f : Word (Option α) ι → γ) (B : Set γ) :
    Insensitive β {x | f (collapseWord (some β) x) ∈ B} := by
  intro x y h
  change f (collapseWord (some β) x) ∈ B ↔ f (collapseWord (some β) y) ∈ B
  rw [h]

set_option maxHeartbeats 1600000 in
theorem insensitive_compl {β : α} {D : Set (Word (Option α) ι)} (h : Insensitive β D) :
    Insensitive β Dᶜ := by
  intro x y he
  exact not_congr (h x y he)

set_option maxHeartbeats 1600000 in
/-- Substitution into a variable word preserves line geometry. -/
def composeLine (W : Subspace η α ι) (L : Line α η) : Line α ι where
  idxFun i := (W.idxFun i).elim some L.idxFun
  proper := by
    obtain ⟨e, he⟩ := L.proper
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨i, by simp [hi, he]⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem composeLine_apply (W : Subspace η α ι) (L : Line α η) (a : α) :
    composeLine W L a = W (L a) := by
  funext i
  cases h : W.idxFun i <;> simp [composeLine, h, Subspace.coe_apply]

set_option maxHeartbeats 1600000 in
/-- Composition of variable words. -/
def composeSpace (V : Subspace η α ι) (W : Subspace ζ α η) : Subspace ζ α ι where
  idxFun i := (V.idxFun i).elim Sum.inl W.idxFun
  proper e := by
    obtain ⟨j, hj⟩ := W.proper e
    obtain ⟨i, hi⟩ := V.proper j
    exact ⟨i, by simp [hi, hj]⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem composeSpace_apply (V : Subspace η α ι) (W : Subspace ζ α η) (x : Word α ζ) :
    composeSpace V W x = V (W x) := by
  funext i
  cases h : V.idxFun i <;> simp [composeSpace, h, Subspace.coe_apply]

set_option maxHeartbeats 1600000 in
theorem subspace_injective (W : Subspace η α ι) : Function.Injective W := by
  intro u v h
  funext e
  obtain ⟨i, hi⟩ := W.proper e
  have hh := congrFun h i
  simpa [Subspace.coe_apply, hi] using hh

set_option maxHeartbeats 1600000 in
theorem lineFree_pullback (W : Subspace η α ι) {B : Set (Word α ι)} (h : LineFree B) :
    LineFree {x | W x ∈ B} := by
  intro L hl
  apply h (composeLine W L)
  intro a
  simpa using hl a

set_option maxHeartbeats 1600000 in
/-- Restricting an insensitive set to a subspace preserves insensitivity. -/
theorem insensitive_pullback (W : Subspace η (Option α) ι) {β : α}
    {D : Set (Word (Option α) ι)} (h : Insensitive β D) :
    Insensitive β {x | W x ∈ D} := by
  intro x y hxy
  apply h (W x) (W y)
  funext i
  cases hi : W.idxFun i with
  | inl a => simp [collapseWord, Subspace.coe_apply, hi]
  | inr e => simpa [collapseWord, Subspace.coe_apply, hi] using congrFun hxy e

set_option maxHeartbeats 1600000 in
/-- Extend an old-alphabet subspace to the enlarged alphabet. -/
def liftSpace (W : Subspace η α ι) : Subspace η (Option α) ι where
  idxFun i := (W.idxFun i).map some id
  proper e := by
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨i, by simp [hi]⟩

set_option maxHeartbeats 1600000 in
/-- The quotient of a lifted tile is the original tile. -/
theorem collapse_liftSpace (β : α) (W : Subspace η α ι) (u : Word (Option α) η) :
    collapseWord (some β) (liftSpace W u) = fun i => some (W (fun e => (u e).getD β) i) := by
  funext i
  cases h : W.idxFun i <;>
    simp [collapseWord, liftSpace, Subspace.coe_apply, h, collapse]

set_option maxHeartbeats 1600000 in
/-- A line's old letters form the expected embedded points after extension. -/
@[simp] theorem liftLine_apply (L : Line α ι) (a : α) :
    L.map some (some a) = fun i => some (L a i) := by
  exact L.map_apply some a

set_option maxHeartbeats 1600000 in
/-- A fixed word concatenated to a subspace is a subspace. -/
def fixLeft (v : Word α ι) (W : Subspace η α κ) : Subspace η α (ι ⊕ κ) where
  idxFun := Sum.elim (fun i => Sum.inl (v i)) W.idxFun
  proper e := by
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨Sum.inr i, hi⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem fixLeft_apply (v : Word α ι) (W : Subspace η α κ) (u : Word α η) :
    fixLeft v W u = Sum.elim v (W u) := by
  funext i
  cases i <;> rfl

set_option maxHeartbeats 1600000 in
/-- The block substitution from Section 4, with a retained coordinate for
 each input letter. -/
def expand (X : ι → Word (Option α) κ) (u : Word (Option α) ι) :
    Word (Option α) (ι ⊕ (ι × κ)) :=
  Sum.elim u (fun ij => collapse (u ij.1) (X ij.1 ij.2))

set_option maxHeartbeats 1600000 in
/-- The extension of a lifted tile lies in an insensitive set if the original
 old-alphabet tile does. -/
theorem liftSpace_subset {β : α} {D : Set (Word (Option α) ι)} (hD : Insensitive β D)
    (W : Subspace η α ι) (hW : ∀ u, (fun i => some (W u i)) ∈ D)
    (u : Word (Option α) η) : liftSpace W u ∈ D := by
  let v : Word α η := fun e => (u e).getD β
  have h : collapseWord (some β) (liftSpace W u) = fun i => some (W v i) :=
    collapse_liftSpace β W u
  have hh : collapseWord (some β) (fun i => some (W v i)) = fun i => some (W v i) := rfl
  exact (hD _ _ (h.trans hh.symm)).2 (hW v)

set_option maxHeartbeats 1600000 in
/-- Disjoint old-alphabet tiles lift to disjoint large-alphabet tiles. -/
theorem liftSpace_disjoint (β : α) (W V : Subspace η α ι)
    (h : ∀ u v, W u ≠ V v) (u v : Word (Option α) η) :
    liftSpace W u ≠ liftSpace V v := by
  intro he
  have hc := congrArg (collapseWord (some β)) he
  rw [collapse_liftSpace, collapse_liftSpace] at hc
  apply h (fun e => (u e).getD β) (fun e => (v e).getD β)
  funext i
  exact Option.some.inj (congrFun hc i)

set_option maxHeartbeats 1600000 in
/-- Concatenation of a line and a subspace, with disjoint variable sets. -/
def productLineSpace (L : Line α ι) (W : Subspace η α κ) : Subspace (Unit ⊕ η) α (ι ⊕ κ) where
  idxFun := Sum.elim (fun i => (L.idxFun i).elim (Sum.inr (Sum.inl ())) Sum.inl)
    (fun j => (W.idxFun j).map id Sum.inr)
  proper e := by
    cases e with
    | inl a =>
      obtain ⟨i, hi⟩ := L.proper
      cases a
      exact ⟨Sum.inl i, by simp [hi]⟩
    | inr e =>
      obtain ⟨j, hj⟩ := W.proper e
      exact ⟨Sum.inr j, by simp [hj]⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem productLineSpace_apply (L : Line α ι) (W : Subspace η α κ)
    (u : Unit ⊕ η → α) : productLineSpace L W u =
      Sum.elim (L (u (Sum.inl ()))) (W (fun e => u (Sum.inr e))) := by
  funext c
  cases c with
  | inl i => cases h : L.idxFun i <;> simp [productLineSpace, Subspace.coe_apply, h]
  | inr j => cases h : W.idxFun j <;> simp [productLineSpace, Subspace.coe_apply, h]

end DensityHalesJewett

/- Averaging.lean -/
/-! Finite averaging and the numerical part of the proof. All expectations here
are finite uniform means; no Ramsey theorem is used. -/
namespace DensityHalesJewett
open scoped BigOperators

noncomputable def mean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

section Mean
variable {ι : Type*} [Fintype ι] [Nonempty ι]

set_option maxHeartbeats 1600000 in
@[simp] theorem mean_const (c : ℝ) : mean (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [mean, Finset.sum_const, nsmul_eq_mul, hn]

set_option maxHeartbeats 1600000 in
theorem mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
theorem mean_add (f g : ι → ℝ) : mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
theorem mean_sub (f g : ι → ℝ) : mean (fun i => f i - g i) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
theorem mean_mul (c : ℝ) (f : ι → ℝ) : mean (fun i => c * f i) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

set_option maxHeartbeats 1600000 in
/-- Observation 2.2, numerical step: every individual deficit is bounded
by the total deficit. `p` is the vector of word-membership probabilities. -/
theorem nearly_uniform {p : ι → ℝ} {ρ ε a : ℝ}
    (hcap : ∀ i, p i ≤ a) (havg : ρ ≤ mean p)
    (hclose : a ≤ ρ + ε / Fintype.card ι) (i : ι) : ρ - ε ≤ p i := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  have hsum : (∑ j, (a - p j)) = (Fintype.card ι : ℝ) * (a - mean p) := by
    rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold mean
    rw [mul_sub]
    field_simp
  have hsingle : a - p i ≤ ∑ j, (a - p j) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hcap j)) (Finset.mem_univ i)
  have he : (Fintype.card ι : ℝ) * (a - ρ) ≤ ε := by
    have hh := (le_div_iff₀ hn).mp (show a - ρ ≤ ε / Fintype.card ι by linarith)
    simpa [mul_comm] using hh
  have ha : ρ ≤ a := by
    calc ρ ≤ mean p := havg
      _ ≤ mean (fun _ : ι => a) := mean_mono hcap
      _ = a := mean_const a
  have hsum' : (Fintype.card ι : ℝ) * (a - mean p) ≤ ε :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left havg a) hn.le).trans he
  linarith

noncomputable def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

noncomputable def prob (P : ι → Prop) : ℝ := mean fun i => indicator (P i)

set_option maxHeartbeats 1600000 in
theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [indicator, h]

set_option maxHeartbeats 1600000 in
theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  classical
  by_cases h : P <;> simp [indicator, h]

set_option maxHeartbeats 1600000 in
theorem prob_nonneg (P : ι → Prop) : 0 ≤ prob P := by
  rw [← mean_const (ι := ι) 0]
  exact mean_mono fun i => indicator_nonneg (P i)

set_option maxHeartbeats 1600000 in
theorem prob_le_one (P : ι → Prop) : prob P ≤ 1 := by
  rw [← mean_const (ι := ι) 1]
  exact mean_mono fun i => indicator_le_one (P i)

set_option maxHeartbeats 1600000 in
/-- Elementary finite union bound; the family is allowed to be empty. -/
theorem indicator_exists_le_sum {κ : Type*} [Fintype κ] (P : κ → Prop) :
    indicator (∃ j, P j) ≤ ∑ j, indicator (P j) := by
  classical
  by_cases h : ∃ j, P j
  · obtain ⟨j, hj⟩ := h
    have hsingle := Finset.single_le_sum (f := fun j => indicator (P j))
      (fun j _ => indicator_nonneg (P j)) (Finset.mem_univ j)
    have hex : ∃ k, P k := ⟨j, hj⟩
    simpa [indicator, hj, hex] using hsingle
  · simp [indicator, h]

set_option maxHeartbeats 1600000 in
/-- The arithmetic in the final display: the missing-line bound forces the
line probability to be at most `3 ε / ρ`. -/
theorem line_probability_bound {ρ ε p c : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hp : 0 ≤ p)
    (hlower : ρ - ε ≤ c) (hupper : c ≤ (ρ + ε) * (1 - p) + ε) :
    p ≤ 3 * ε / ρ := by
  apply (le_div_iff₀ hρ).2
  nlinarith [mul_nonneg hε hp]

set_option maxHeartbeats 1600000 in
/-- The final contradiction, with the smaller-alphabet density bound, the
union bound, and the missing-line estimate as explicit hypotheses. -/
theorem final_contradiction {ρ ε a l e : ℝ}
    (_hρ : 0 < ρ) (_hε : 0 ≤ ε) (_hl : 0 ≤ l)
    (hchoice : a + ε * (1 + 3 * l / ρ) < ρ)
    (hlower : ρ - ε ≤ e) (hupper : e ≤ a + l * (3 * ε / ρ)) : False := by
  have heq : ε * (1 + 3 * l / ρ) = ε + l * (3 * ε / ρ) := by ring
  rw [heq] at hchoice
  linarith

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
/-- Changing the sample space by a bijection preserves the finite mean. -/
theorem mean_equiv {κ : Type*} [Fintype κ] (e : ι ≃ κ) (f : κ → ℝ) :
    mean (fun i => f (e i)) = mean f := by
  unfold mean
  rw [e.sum_comp, Fintype.card_congr e]

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
/-- Fubini for finite uniform sampling, in product form. -/
theorem mean_prod {κ : Type*} [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun ij : ι × κ => f ij.1 ij.2) = mean (fun i => mean (f i)) := by
  unfold mean
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type', div_eq_mul_inv, ← Finset.sum_mul]
  rw [mul_inv_rev]
  ring

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
/-- Fubini for two independently sampled variables. -/
theorem mean_comm {κ : Type*} [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  unfold mean
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
/-- Linearity through a finite sum. -/
theorem mean_sum {κ : Type*} [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun i => ∑ j, f i j) = ∑ j, mean (fun i => f i j) := by
  unfold mean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

set_option maxHeartbeats 1600000 in
/-- Finite union bound in probability form. -/
theorem prob_exists_le_sum {κ : Type*} [Fintype κ] (P : ι → κ → Prop) :
    prob (fun i => ∃ j, P i j) ≤ ∑ j, prob (fun i => P i j) := by
  unfold prob
  rw [← mean_sum]
  exact mean_mono fun i => indicator_exists_le_sum (P i)

omit [Nonempty ι] in
set_option maxHeartbeats 1600000 in
/-- Uniform probability agrees exactly with cardinality density. -/
theorem prob_eq_card (P : ι → Prop) [DecidablePred P] :
    prob P = ((Finset.univ.filter P).card : ℝ) / Fintype.card ι := by
  unfold prob mean indicator
  congr 1
  rw [← Finset.sum_boole (R := ℝ) P Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P i <;> simp [hi]

set_option maxHeartbeats 1600000 in
/-- Averaging the deterministic missing-line inequality. -/
theorem average_missing {c m : ι → ℝ} {τ ε : ℝ}
    (h : ∀ i, c i ≤ τ * (1 - m i) + ε) : mean c ≤ τ * (1 - mean m) + ε := by
  calc
    mean c ≤ mean (fun i => τ * (1 - m i) + ε) := mean_mono h
    _ = _ := by rw [mean_add, mean_mul, mean_sub, mean_const, mean_const]

end Mean
end DensityHalesJewett

/- Sections.lean -/
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance sectionsDecEq {X : Type*} : DecidableEq X := Classical.decEq X

noncomputable instance lineFintype {α ι : Type*} [Fintype α] [Fintype ι] : Fintype (Line α ι) :=
  Fintype.ofInjective Line.idxFun (by intro a b h; exact Line.ext h)

noncomputable def density {X : Type*} [Fintype X] (A : Set X) : ℝ := prob (· ∈ A)

def SubspaceFree (η : Type*) (A : Set (Word α ι)) : Prop :=
  ∀ W : Subspace η α ι, ¬ ∀ u, W u ∈ A

variable {α ι κ : Type*} [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ]

omit [Nonempty α] in
set_option maxHeartbeats 1600000 in
/-- The density of a set equals the mean density of its coordinate sections. -/
theorem density_sections (A : Set (Word α (ι ⊕ κ))) :
    density A = mean (fun y : Word α κ => density {x : Word α ι | Sum.elim x y ∈ A}) := by
  classical
  unfold density prob
  let e := (Equiv.sumArrowEquivProdArrow ι κ α).symm
  rw [← mean_equiv e (fun w => indicator (w ∈ A))]
  change mean (fun xy : Word α ι × Word α κ => indicator (Sum.elim xy.1 xy.2 ∈ A)) = _
  calc
    _ = mean (fun x : Word α ι => mean (fun y : Word α κ => indicator (Sum.elim x y ∈ A))) :=
      mean_prod (fun x y => indicator (Sum.elim x y ∈ A))
    _ = _ := mean_comm (fun (x : Word α ι) (y : Word α κ) => indicator (Sum.elim x y ∈ A))

omit [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 1600000 in
/-- A fixed-tail section of a line-free set is line-free. -/
theorem left_section_lineFree {A : Set (Word α (ι ⊕ κ))} (hA : LineFree A) (y : Word α κ) :
    LineFree {x : Word α ι | Sum.elim x y ∈ A} := by
  intro L hL
  exact hA (L.horizontal y) (fun a => by simpa using hL a)

omit [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 1600000 in
/-- A fixed-prefix section of a line-free set is line-free. -/
theorem right_section_lineFree {A : Set (Word α (ι ⊕ κ))} (hA : LineFree A) (x : Word α ι) :
    LineFree {y : Word α κ | Sum.elim x y ∈ A} := by
  intro L hL
  exact hA (L.vertical x) (fun a => by simpa using hL a)

set_option maxHeartbeats 1600000 in
/-- Observation 2.2: an almost-extremal set has random coordinate sections
with nearly uniform one-point probabilities. The density cap and proximity
assumptions are supplied by the extremal sequence in the paper. -/
theorem nearly_uniform_sections {A : Set (Word α (ι ⊕ κ))} (hA : LineFree A)
    {ρ ε a : ℝ} (havg : ρ ≤ density A)
    (hcap : ∀ B : Set (Word α κ), LineFree B → density B ≤ a)
    (hclose : a ≤ ρ + ε / Fintype.card (Word α ι)) :
    ∃ B : Word α κ → Set (Word α ι), (∀ y, LineFree (B y)) ∧
      ∀ x, ρ - ε ≤ prob (fun y => x ∈ B y) := by
  classical
  let B : Word α κ → Set (Word α ι) := fun y => {x | Sum.elim x y ∈ A}
  refine ⟨B, fun y => left_section_lineFree hA y, ?_⟩
  let p : Word α ι → ℝ := fun x => prob (fun y => x ∈ B y)
  have hp : ∀ x, p x ≤ a := fun x => hcap _ (right_section_lineFree hA x)
  have hm : ρ ≤ mean p := by
    change ρ ≤ mean (fun x : Word α ι => mean (fun y : Word α κ => indicator (Sum.elim x y ∈ A)))
    rw [mean_comm]
    exact (density_sections A) ▸ havg
  exact nearly_uniform hp hm hclose

omit [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] in
set_option maxHeartbeats 1600000 in
/-- The common section of a line is free of `η`-subspaces if the whole set
is free of `(Unit ⊕ η)`-subspaces. -/
theorem common_section_free {η : Type*} {A : Set (Word α (ι ⊕ κ))}
    (hA : SubspaceFree (Unit ⊕ η) A) (L : Line α ι) :
    SubspaceFree η {y : Word α κ | ∀ a, Sum.elim (L a) y ∈ A} := by
  intro W hW
  apply hA (productLineSpace L W)
  intro u
  rw [productLineSpace_apply]
  exact hW (fun e => u (Sum.inr e)) (u (Sum.inl ()))

set_option maxHeartbeats 1600000 in
/-- Delete the point at one fixed letter from each contained line. -/
theorem density_le_delete (P : Set (Word α ι)) {a : ℝ}
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a) :
    density P ≤ a + (∑ L : Line α ι, indicator (∀ x, L x ∈ P)) /
      Fintype.card (Word α ι) := by
  classical
  let c : α := Classical.arbitrary α
  let F : Finset (Line α ι) := Finset.univ.filter (fun L => ∀ x, L x ∈ P)
  let D := F.image (fun L => L c)
  let B : Set (Word α ι) := {w | w ∈ P ∧ w ∉ D}
  have hfree : LineFree B := by
    intro L hL
    have hF : L ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => (hL x).1⟩
    exact (hL c).2 (Finset.mem_image.mpr ⟨L,hF,rfl⟩)
  have hc : (Finset.univ.filter (fun w => w ∈ P)).card ≤
      (Finset.univ.filter (fun w => w ∈ B)).card + F.card := by
    calc
      _ ≤ ((Finset.univ.filter (fun w => w ∈ B)) ∪ D).card := by
        apply Finset.card_le_card
        intro w hw
        have hP := (Finset.mem_filter.mp hw).2
        by_cases hD : w ∈ D
        · exact Finset.mem_union.mpr (Or.inr hD)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hD⟩))
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hn : 0 < (Fintype.card (Word α ι) : ℝ) := by positivity
  have hc' : (↑(Finset.univ.filter (fun w => w ∈ P)).card : ℝ) ≤
      ↑(Finset.univ.filter (fun w => w ∈ B)).card + ↑F.card := by exact_mod_cast hc
  have hcount : (∑ L : Line α ι, indicator (∀ x, L x ∈ P)) = (F.card : ℝ) := by
    unfold F
    rw [← Finset.sum_boole (R := ℝ) (fun L : Line α ι => ∀ x, L x ∈ P) Finset.univ]
    apply Finset.sum_congr rfl
    intro L _
    simp [indicator]
  have hB := hsmall B hfree
  unfold density at hB ⊢
  rw [prob_eq_card] at hB ⊢
  rw [hcount]
  calc
    _ ≤ ((↑(Finset.univ.filter (fun w => w ∈ B)).card : ℝ) + ↑F.card) /
        Fintype.card (Word α ι) := div_le_div_of_nonneg_right hc' hn.le
    _ = _ + _ := add_div _ _ _
    _ ≤ _ := by linarith

set_option maxHeartbeats 1600000 in
/-- Average the deletion bound over a family. -/
theorem mean_density_le_sum_sharp {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a : ℝ}
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a) :
    mean (fun r => density (P r)) ≤ a +
      (∑ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r)) /
      Fintype.card (Word α ι) := by
  calc
    _ ≤ mean (fun r => a + (∑ L : Line α ι, indicator (∀ x, L x ∈ P r)) /
      Fintype.card (Word α ι)) := mean_mono fun r => density_le_delete (P r) hsmall
    _ = _ := by
      rw [mean_add, mean_const]
      simp only [div_eq_mul_inv, mul_comm _ ((Fintype.card (Word α ι) : ℝ)⁻¹)]
      rw [mean_mul, mean_sum]
      rfl

set_option maxHeartbeats 1600000 in
theorem mean_density_le_sharp {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a b : ℝ}
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a)
    (hline : ∀ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) ≤ b) :
    mean (fun r => density (P r)) ≤ a + (Fintype.card (Line α ι) : ℝ) /
      Fintype.card (Word α ι) * b := by
  rw [div_mul_eq_mul_div]
  refine (mean_density_le_sum_sharp P hsmall).trans (add_le_add_right ?_ a)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun L _ => hline L)).trans
    (by simp [nsmul_eq_mul])

set_option maxHeartbeats 1600000 in
/-- The weaker bound, for compatibility with the earlier proof. -/
theorem mean_density_le_sum {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a : ℝ} (_ha : 0 ≤ a)
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a) :
    mean (fun r => density (P r)) ≤ a + ∑ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) := by
  refine (mean_density_le_sum_sharp P hsmall).trans (add_le_add_right ?_ a)
  exact div_le_self (Finset.sum_nonneg fun L _ => prob_nonneg _) (by exact_mod_cast Fintype.card_pos (α := Word α ι))

set_option maxHeartbeats 1600000 in
/-- Use a common bound for the probability of each line. -/
theorem mean_density_le {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Set (Word α ι)) {a b : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a)
    (hline : ∀ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) ≤ b) :
    mean (fun r => density (P r)) ≤ a + (Fintype.card (Line α ι) : ℝ) * b := by
  refine (mean_density_le_sum P ha hsmall).trans (add_le_add_right ?_ a)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun L _ => hline L)).trans
    (by simp [nsmul_eq_mul])

set_option maxHeartbeats 1600000 in
/-- Observation 2.1: exact finite recurrence, given upper bounds for the
extremal densities in the smaller cubes. -/
theorem multidimensional_step {η : Type*} {A : Set (Word α (ι ⊕ κ))}
    (hA : SubspaceFree (Unit ⊕ η) A) {a b : ℝ} (_ha : 0 ≤ a)
    (hline : ∀ B : Set (Word α ι), LineFree B → density B ≤ a)
    (hspace : ∀ B : Set (Word α κ), SubspaceFree η B → density B ≤ b) :
    density A ≤ a + (Fintype.card (Line α ι) : ℝ) / Fintype.card (Word α ι) * b := by
  classical
  rw [density_sections]
  exact mean_density_le_sharp _ hline (fun L => hspace _ (common_section_free hA L))

end DensityHalesJewett

/- Tiling.lean -/
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance tilingDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- Sum over the range of an injection. The summation on the right counts each
point of the range exactly once, including when the domain is empty. -/
theorem sum_range_indicator {X Y : Type*} [Fintype X] [Fintype Y]
    (f : Y → X) (hf : Function.Injective f) (P : X → Prop) :
    (∑ x, indicator (P x ∧ ∃ y, f y = x)) = ∑ y, indicator (P (f y)) := by
  classical
  let S := Finset.univ.image f
  have hmem (x : X) : x ∈ S ↔ ∃ y, f y = x := by simp [S]
  calc
    _ = ∑ x ∈ S, indicator (P x ∧ ∃ y, f y = x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      have hn : ¬ ∃ y, f y = x := fun he => hx ((hmem x).2 he)
      simp [indicator, hn]
    _ = ∑ x ∈ S, indicator (P x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [indicator, (hmem x).1 hx]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hf h)

set_option maxHeartbeats 1600000 in
/-- Numerical tiling argument: `K` indexes tiles, `U` their equally-sized
parameter cubes, and the injective map `f` enumerates the covered points. -/
theorem tiling_bound {X K U : Type*} [Fintype X] [Nonempty X]
    [Fintype K] [Fintype U] [Nonempty U]
    (f : K × U → X) (hf : Function.Injective f) (C M : X → Prop)
    {τ ε : ℝ} (hτ : 0 ≤ τ)
    (hdisj : ∀ x, C x → ¬ M x)
    (hconstant : ∀ t : K, (∀ u, M (f (t,u))) ∨ (∀ u, ¬ M (f (t,u))))
    (hlocal : ∀ t : K, mean (fun u : U => indicator (C (f (t,u)))) ≤ τ)
    (herror : prob (fun x => ¬ ∃ z, f z = x) ≤ ε) :
    prob C ≤ τ * (1 - prob M) + ε := by
  classical
  let R (x : X) : Prop := ∃ z, f z = x
  have hn : 0 < (Fintype.card U : ℝ) := by positivity
  have hsum (t : K) : (∑ u : U, indicator (C (f (t,u)))) ≤
      τ * ∑ u : U, indicator (¬ M (f (t,u))) := by
    rcases hconstant t with hm | hm
    · have hc (u : U) : ¬ C (f (t,u)) := fun h => hdisj _ h (hm u)
      simp [indicator, hc, hm]
    · have hlocal' := (div_le_iff₀ hn).mp (hlocal t)
      simpa [indicator, hm, nsmul_eq_mul, mul_comm] using hlocal'
  have hmass : prob (fun x => C x ∧ R x) ≤ τ * prob (fun x => ¬ M x ∧ R x) := by
    unfold prob mean
    change (∑ x, indicator (C x ∧ ∃ z, f z = x)) / _ ≤
      τ * ((∑ x, indicator (¬ M x ∧ ∃ z, f z = x)) / _)
    rw [sum_range_indicator f hf C, sum_range_indicator f hf (fun x => ¬ M x)]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hsum t
  have hrem : prob (fun x => ¬ R x) ≤ ε := herror
  have hsplit : prob C ≤ prob (fun x => C x ∧ R x) + prob (fun x => ¬ R x) := by
    unfold prob
    rw [← mean_add]
    apply mean_mono
    intro x
    by_cases hc : C x <;> by_cases hr : R x <;> simp [indicator, hc, hr]
  have hcover : prob (fun x => ¬ M x ∧ R x) ≤ 1 - prob M := by
    have heq : prob (fun x => ¬ M x) = 1 - prob M := by
      unfold prob
      rw [← mean_const (ι := X) 1, ← mean_sub]
      congr 1
      funext x
      by_cases h : M x <;> simp [indicator, h]
    rw [← heq]
    apply mean_mono
    intro x
    by_cases hm : M x <;> by_cases hr : R x <;> simp [indicator, hm, hr]
  exact hsplit.trans ((add_le_add hmass hrem).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hcover hτ) ε))

variable {α κ η K : Type*} [Fintype α] [Fintype κ]
  [Fintype η] [Fintype K]

set_option maxHeartbeats 1600000 in
/-- A finite family of disjoint subspaces covering all but `ε` of the cube.
The family may be empty; its index type is finite. -/
structure Partition (T : K → Subspace η (Option α) κ) (ε : ℝ) : Prop where
  injective : Function.Injective (fun z : K × Word (Option α) η => T z.1 z.2)
  error : prob (fun x : Word (Option α) κ => ¬ ∃ z : K × Word (Option α) η, T z.1 z.2 = x) ≤ ε

end DensityHalesJewett

/- Packing.lean -/
namespace DensityHalesJewett
open Combinatorics

set_option maxHeartbeats 1600000 in
/-- A packing of `D` by tiles satisfying a prescribed predicate. -/
def IsPacking {X : Type*} (Tile : Set X → Prop) (D : Set X) (F : Finset (Set X)) : Prop :=
  (∀ T ∈ F, Tile T ∧ T ⊆ D) ∧
  ∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U

def uncovered {X : Type*} (D : Set X) (F : Finset (Set X)) : Set X :=
  {x | x ∈ D ∧ ∀ T ∈ F, x ∉ T}

set_option maxHeartbeats 1600000 in
/-- Maximal packing exists and leaves no eligible nonempty tile in the residual.
This is the finite maximality argument used in Lemma 3.3. -/
theorem maximal_packing {X : Type*} [Fintype X] (Tile : Set X → Prop) (D : Set X) :
    ∃ F : Finset (Set X), IsPacking Tile D F ∧
      ∀ T, Tile T → T.Nonempty → ¬ T ⊆ uncovered D F := by
  classical
  let S := Finset.univ.filter (IsPacking Tile D)
  have he : (∅ : Finset (Set X)) ∈ S := by simp [S, IsPacking]
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, he⟩
  have hgood : IsPacking Tile D F := (Finset.mem_filter.mp hF).2
  refine ⟨F, hgood, ?_⟩
  intro T hT hn hsub
  have hnot : T ∉ F := by
    intro hmem
    obtain ⟨x, hx⟩ := hn
    exact (hsub hx).2 T hmem hx
  have hdis (U : Set X) (hU : U ∈ F) : Disjoint T U := by
    rw [Set.disjoint_left]
    intro x hx
    exact (hsub hx).2 U hU
  have hnew : IsPacking Tile D (insert T F) := by
    constructor
    · intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact ⟨hT, fun x hx => (hsub hx).1⟩
      · exact hgood.1 U hU
    · intro U hU V hV hne
      by_cases hUT : U = T
      · subst U
        have hv : V ∈ F := (Finset.mem_insert.mp hV).resolve_left (Ne.symm hne)
        exact hdis V hv
      · have hu : U ∈ F := (Finset.mem_insert.mp hU).resolve_left hUT
        by_cases hVT : V = T
        · subst V
          exact (hdis U hu).symm
        · have hv : V ∈ F := (Finset.mem_insert.mp hV).resolve_left hVT
          exact hgood.2 U hu V hv hne
  have hmem : insert T F ∈ S := by simp [S, hnew]
  have hh := hmax _ hmem
  rw [Finset.card_insert_of_notMem hnot] at hh
  omega

set_option maxHeartbeats 1600000 in
/-- The maximal residual contains no combinatorial subspace, even for the
one-letter alphabet. The tiles are their actual sets of evaluations. -/
theorem maximal_subspace_packing {α ι η : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] [DecidableEq ι] (D : Set (Word α ι)) :
    ∃ F : Finset (Set (Word α ι)),
      IsPacking (fun T => ∃ W : Subspace η α ι, T = Set.range W) D F ∧
      SubspaceFree η (uncovered D F) := by
  classical
  obtain ⟨F, hF, hmax⟩ := maximal_packing (fun T => ∃ W : Subspace η α ι, T = Set.range W) D
  refine ⟨F, hF, ?_⟩
  intro W hW
  apply hmax (Set.range W) ⟨W, rfl⟩ (Set.range_nonempty W)
  rintro x ⟨u, rfl⟩
  exact hW u

set_option maxHeartbeats 1600000 in
/-- The selected tiles in a section depend only on that section. Removing them
preserves insensitivity in the coordinates outside the processed block. -/
theorem residual_tail_insensitive {α ι κ : Type*} (β : α)
    (D : Set (Word (Option α) (ι ⊕ κ))) (hD : Insensitive β D)
    (chooseTiles : Set (Word (Option α) ι) → Set (Word (Option α) ι))
    (x : Word (Option α) ι) :
    Insensitive β {y : Word (Option α) κ | Sum.elim x y ∈ D ∧
      x ∉ chooseTiles {v | Sum.elim v y ∈ D}} := by
  intro y y' hy
  have hsection : {v : Word (Option α) ι | Sum.elim v y ∈ D} =
      {v : Word (Option α) ι | Sum.elim v y' ∈ D} := by
    ext v
    apply hD
    funext c
    cases c with
    | inl i => rfl
    | inr j => exact congrFun hy j
  change (Sum.elim x y ∈ D ∧ x ∉ chooseTiles {v | Sum.elim v y ∈ D}) ↔
    (Sum.elim x y' ∈ D ∧ x ∉ chooseTiles {v | Sum.elim v y' ∈ D})
  rw [hsection]
  exact and_congr (Set.ext_iff.mp hsection x) Iff.rfl

set_option maxHeartbeats 1600000 in
/-- The two contributions in the recursive block estimate. A pure first
block contributes at most `δ * p`; on all other first blocks the recursive
tail error is at most `e`. -/
theorem block_error_from_sections {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (Pure : X → Prop) (E : X → Y → Prop)
    {δ e : ℝ} (_he : 0 ≤ e)
    (hpure : ∀ y, prob (fun x => E x y ∧ Pure x) ≤ δ * prob Pure)
    (hrest : ∀ x, ¬ Pure x → prob (E x) ≤ e) :
    prob (fun xy : X × Y => E xy.1 xy.2) ≤ prob Pure * δ + (1 - prob Pure) * e := by
  classical
  have hsplit (xy : X × Y) : indicator (E xy.1 xy.2) =
      indicator (E xy.1 xy.2 ∧ Pure xy.1) + indicator (E xy.1 xy.2 ∧ ¬ Pure xy.1) := by
    by_cases h : E xy.1 xy.2 <;> by_cases hp : Pure xy.1 <;> simp [indicator, h, hp]
  have h1 : prob (fun xy : X × Y => E xy.1 xy.2 ∧ Pure xy.1) ≤ δ * prob Pure := by
    have h := mean_mono hpure
    rw [mean_const] at h
    unfold prob at h ⊢
    rw [mean_prod (fun x y => indicator (E x y ∧ Pure x)), mean_comm]
    exact h
  have h2 : prob (fun xy : X × Y => E xy.1 xy.2 ∧ ¬ Pure xy.1) ≤ e * (1 - prob Pure) := by
    have hx (x : X) : prob (fun y => E x y ∧ ¬ Pure x) ≤ e * indicator (¬ Pure x) := by
      by_cases hp : Pure x
      · simp [prob, indicator, hp]
      · simpa [indicator, hp] using hrest x hp
    have h := mean_mono hx
    rw [mean_mul] at h
    have hc : prob (fun x => ¬ Pure x) = 1 - prob Pure := by
      unfold prob
      rw [← mean_const (ι := X) 1, ← mean_sub]
      congr 1
      funext x
      by_cases hh : Pure x <;> simp [indicator, hh]
    change mean (fun x => prob (fun y => E x y ∧ ¬ Pure x)) ≤ e * prob (fun x => ¬ Pure x) at h
    rw [hc] at h
    unfold prob
    rw [mean_prod (fun x y => indicator (E x y ∧ ¬ Pure x))]
    exact h
  have hh : prob (fun xy : X × Y => E xy.1 xy.2) =
      prob (fun xy : X × Y => E xy.1 xy.2 ∧ Pure xy.1) +
      prob (fun xy : X × Y => E xy.1 xy.2 ∧ ¬ Pure xy.1) := by
    unfold prob
    rw [← mean_add]
    congr 1
    funext xy
    exact hsplit xy
  rw [hh]
  nlinarith

end DensityHalesJewett

/- Final.lean -/
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance finalDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- Averaging the density and union bounding lines gives the final inequality
of Section 4, for an arbitrary finite probability space of random sets.
The upper bound for the probability of each line is an explicit hypothesis. -/
theorem final_step {α ι R : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    [Fintype R] [Nonempty R] (P : R → Set (Word α ι)) {ρ ε a : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hchoice : a + ε * (1 + 3 * Fintype.card (Line α ι) / ρ) < ρ)
    (hsmall : ∀ S : Set (Word α ι), LineFree S → density S ≤ a)
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ P r))
    (hline : ∀ L : Line α ι, prob (fun r => ∀ x, L x ∈ P r) ≤ 3 * ε / ρ) : False := by
  classical
  have hlow : ρ - ε ≤ mean (fun r => density (P r)) := by
    unfold density prob
    rw [mean_comm]
    simpa only [mean_const, prob] using mean_mono (fun w : Word α ι => hpoint w)
  exact final_contradiction hρ hε (by positivity) hchoice hlow
    (mean_density_le P ha hsmall hline)

end DensityHalesJewett

/- Extremal.lean -/
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance extremalDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- A maximum exists in the finite family of line-free sets. -/
theorem exists_extremal (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    ∃ A : Set (Word α ι), LineFree A ∧ ∀ B : Set (Word α ι), LineFree B → density B ≤ density A := by
  classical
  let S := Finset.univ.filter (fun A : Set (Word α ι) => LineFree A)
  have he : (∅ : Set (Word α ι)) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro L hL
    exact hL (Classical.arbitrary α)
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S density ⟨∅, he⟩
  exact ⟨A, (Finset.mem_filter.mp hA).2, fun B hB => hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩

noncomputable def extremalSet (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] : Set (Word α ι) :=
  Classical.choose (exists_extremal α ι)

noncomputable def extremal (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] : ℝ :=
  density (extremalSet α ι)

set_option maxHeartbeats 1600000 in
theorem extremalSet_free (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    LineFree (extremalSet α ι) := (Classical.choose_spec (exists_extremal α ι)).1

set_option maxHeartbeats 1600000 in
theorem density_le_extremal {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    {B : Set (Word α ι)} (hB : LineFree B) : density B ≤ extremal α ι :=
  (Classical.choose_spec (exists_extremal α ι)).2 B hB

set_option maxHeartbeats 1600000 in
theorem extremal_nonneg (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    0 ≤ extremal α ι := prob_nonneg _

set_option maxHeartbeats 1600000 in
theorem extremal_le_one (α ι : Type*) [Fintype α] [Nonempty α] [Fintype ι] :
    extremal α ι ≤ 1 := prob_le_one _

set_option maxHeartbeats 1600000 in
/-- Reindexing coordinates transports a line-free set. -/
theorem extremal_equiv_le {α I J : Type*} [Fintype α] [Nonempty α] [Fintype I] [Fintype J]
    (e : I ≃ J) : extremal α I ≤ extremal α J := by
  let A := extremalSet α I
  let f : Word α J ≃ Word α I := e.arrowCongr (Equiv.refl α) |>.symm
  let B : Set (Word α J) := {w | f w ∈ A}
  have hb : LineFree B := by
    intro L hL
    let V : Line α I := {
      idxFun := fun i => L.idxFun (e i)
      proper := by
        obtain ⟨j, hj⟩ := L.proper
        exact ⟨e.symm j, by simpa using hj⟩ }
    apply extremalSet_free α I V
    intro a
    exact hL a
  have he : density B = density A := by
    unfold density prob
    exact mean_equiv f (fun w => indicator (w ∈ A))
  change density A ≤ extremal α J
  rw [← he]
  exact density_le_extremal hb

set_option maxHeartbeats 1600000 in
/-- Reindexing the coordinates does not change the extremal density. -/
theorem extremal_equiv {α ι κ : Type*} [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) : extremal α ι = extremal α κ :=
  le_antisymm (extremal_equiv_le e) (extremal_equiv_le e.symm)

set_option maxHeartbeats 1600000 in
/-- Adding coordinates cannot increase the maximum line-free density. -/
theorem extremal_sum_le (α ι κ : Type*) [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ] :
    extremal α (ι ⊕ κ) ≤ extremal α ι := by
  unfold extremal
  let A := extremalSet α (ι ⊕ κ)
  calc
    _ = mean (fun y : Word α κ => density {x : Word α ι | Sum.elim x y ∈ A}) := by
      convert density_sections A using 1
      congr 1
      try apply Subsingleton.elim
    _ ≤ mean (fun _ : Word α κ => density (extremalSet α ι)) :=
      mean_mono fun y => density_le_extremal (left_section_lineFree (extremalSet_free α _) y)
    _ = _ := mean_const _

set_option maxHeartbeats 1600000 in
/-- The limiting extremal density is the infimum of all positive dimensions.
The proof only needs this infimum, not a limit theorem. -/
noncomputable def extremalInf (α : Type*) [Fintype α] [Nonempty α] : ℝ :=
  ⨅ n : ℕ, extremal α (Fin (n+1))

set_option maxHeartbeats 1600000 in
theorem extremalInf_bdd (α : Type*) [Fintype α] [Nonempty α] :
    BddBelow (Set.range fun n : ℕ => extremal α (Fin (n+1))) :=
  ⟨0, by rintro x ⟨n, rfl⟩; exact extremal_nonneg _ _⟩

set_option maxHeartbeats 1600000 in
theorem inf_le_extremal (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    extremalInf α ≤ extremal α (Fin (n+1)) := ciInf_le (extremalInf_bdd α) n

set_option maxHeartbeats 1600000 in
theorem exists_near_inf (α : Type*) [Fintype α] [Nonempty α] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, extremal α (Fin (n+1)) < extremalInf α + ε := by
  by_contra! h
  have he : extremalInf α + ε ≤ extremalInf α := le_ciInf h
  linarith

set_option maxHeartbeats 1600000 in
/-- The infimum bounds every nonempty finite coordinate type. -/
theorem inf_le_extremal_type (α ι : Type*) [Fintype α] [Nonempty α]
    [Fintype ι] [Nonempty ι] : extremalInf α ≤ extremal α ι := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, Fintype.card ι = n+1 := ⟨Fintype.card ι - 1, by omega⟩
  calc
    extremalInf α ≤ extremal α (Fin (n+1)) := inf_le_extremal α n
    _ = extremal α (Fin (Fintype.card ι)) := by rw [hn']
    _ = extremal α ι := (extremal_equiv (Fintype.equivFin ι)).symm


set_option maxHeartbeats 1600000 in
/-- Observation 2.2, at a fixed sufficiently near-extremal dimension. -/
theorem uniform_sections_at {α I J : Type*} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Nonempty J] {ε : ℝ}
    (hc : extremal α J ≤ extremalInf α + ε / Fintype.card (Word α I)) :
    ∃ B : Word α J → Set (Word α I), (∀ y, LineFree (B y)) ∧
      ∀ x, extremalInf α - ε ≤ prob (fun y => x ∈ B y) := by
  let A := extremalSet α (I ⊕ J)
  have hfree : LineFree A := extremalSet_free α _
  have hInf : extremalInf α ≤ density A := by
    have hh := inf_le_extremal_type α (I ⊕ J)
    unfold extremal at hh
    convert hh using 1
    congr 1
    apply Subsingleton.elim
  have hcap (B : Set (Word α J)) (hB : LineFree B) : density B ≤ extremal α J :=
    density_le_extremal hB
  apply nearly_uniform_sections hfree hInf hcap
  exact hc

set_option maxHeartbeats 1600000 in
/-- Observation 2.2: an actual finite uniform random line-free set whose
one-word probabilities are at least the extremal infimum minus epsilon. -/
theorem uniform_sections_exists (α I : Type*) [Fintype α] [Nonempty α]
    [Fintype I] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ B : Word α (Fin (n+1)) → Set (Word α I),
      (∀ y, LineFree (B y)) ∧ ∀ x, extremalInf α - ε ≤ prob (fun y => x ∈ B y) := by
  have hn : 0 < (Fintype.card (Word α I) : ℝ) := by positivity
  obtain ⟨n,hclose⟩ := exists_near_inf α (div_pos hε hn)
  refine ⟨n, ?_⟩
  have h := uniform_sections_at (α := α) (I := I) (J := Fin (n+1)) hclose.le
  obtain ⟨B,hB,hp⟩ := h
  refine ⟨B,hB,?_⟩
  intro x
  convert hp x using 1
  congr 1
  apply Subsingleton.elim

end DensityHalesJewett

/- Construction.lean -/
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators

noncomputable local instance constructionDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- A family of actual sets of evaluations (not variable-word representatives). -/
def IsTile (η : Type*) (T : Set (Word A I)) : Prop :=
  ∃ W : Subspace η A I, T = Set.range W

def Covered {X : Type*} (F : Set (Set X)) (x : X) : Prop :=
  ∃ T ∈ F, x ∈ T

def Residual {X : Type*} (D : Set X) (F : Set (Set X)) : Set X :=
  {x | x ∈ D ∧ ¬ Covered F x}

structure PackingFamily (η : Type*) (D : Set (Word A I))
    (F : Set (Set (Word A I))) : Prop where
  tile : ∀ T ∈ F, IsTile η T
  inside : ∀ T ∈ F, T ⊆ D
  disjoint : ∀ T ∈ F, ∀ U ∈ F, T ≠ U → Disjoint T U

set_option maxHeartbeats 1600000 in
theorem packing_empty (η : Type*) (D : Set (Word A I)) :
    PackingFamily η D ∅ := by constructor <;> simp

set_option maxHeartbeats 1600000 in
theorem packing_union {η A I : Type*} {D : Set (Word A I)}
    {F G : Set (Set (Word A I))} (hF : PackingFamily η D F)
    (hG : PackingFamily η (Residual D F) G) : PackingFamily η D (F ∪ G) := by
  constructor
  · intro T hT
    exact hT.elim (hF.tile T) (hG.tile T)
  · intro T hT x hx
    rcases hT with h | h
    · exact hF.inside T h hx
    · exact (hG.inside T h hx).1
  · intro T hT U hU hne
    have cross {T U : Set (Word A I)} (hT : T ∈ F) (hU : U ∈ G) : Disjoint T U := by
      rw [Set.disjoint_left]
      intro x hx hu
      exact (hG.inside U hU hu).2 ⟨T, hT, hx⟩
    rcases hT with ht | ht <;> rcases hU with hu | hu
    · exact hF.disjoint T ht U hu hne
    · exact cross ht hu
    · exact (cross hu ht).symm
    · exact hG.disjoint T ht U hu hne

set_option maxHeartbeats 1600000 in
theorem residual_union {X : Type*} (D : Set X) (F G : Set (Set X)) :
    Residual D (F ∪ G) = Residual (Residual D F) G := by
  ext x
  simp only [Residual, Set.mem_ofPred_eq, Covered, Set.mem_union]
  constructor
  · rintro ⟨hD, h⟩
    exact ⟨⟨hD, fun ⟨T, ht, hx⟩ => h ⟨T, Or.inl ht, hx⟩⟩,
      fun ⟨T, ht, hx⟩ => h ⟨T, Or.inr ht, hx⟩⟩
  · rintro ⟨⟨hD, hf⟩, hg⟩
    exact ⟨hD, fun ⟨T, ht, hx⟩ => ht.elim (fun h => hf ⟨T,h,hx⟩) (fun h => hg ⟨T,h,hx⟩)⟩

def embedOld (u : Word α I) : Word (Option α) I := fun i => some (u i)

set_option maxHeartbeats 1600000 in
theorem embedOld_injective : Function.Injective (@embedOld α I) := by
  intro u v h
  funext i
  exact Option.some.inj (congrFun h i)

set_option maxHeartbeats 1600000 in
@[simp] theorem liftSpace_old (W : Subspace η α I) (u : Word α η) :
    liftSpace W (embedOld u) = embedOld (W u) := by
  funext i
  cases h : W.idxFun i <;> simp [liftSpace, embedOld, Subspace.coe_apply, h]

set_option maxHeartbeats 1600000 in
/-- The packing step on a single block, lifted from the smaller alphabet. -/
theorem one_block_packing {η α I : Type*} [Fintype α] [Nonempty α] [Fintype I]
    (β : α) (D : Set (Word (Option α) I)) (hD : Insensitive β D)
    {δ : ℝ} (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ) :
    ∃ F : Set (Set (Word (Option α) I)), PackingFamily η D F ∧
      prob (fun u : Word α I => embedOld u ∈ Residual D F) ≤ δ := by
  classical
  let D₀ : Set (Word α I) := {u | embedOld u ∈ D}
  obtain ⟨G, hG, hfree⟩ := maximal_subspace_packing (η := η) D₀
  let W (t : {T // T ∈ G}) : Subspace η α I :=
    Classical.choose ((hG.1 t.1 t.2).1)
  have hw (t : {T // T ∈ G}) : t.1 = Set.range (W t) :=
    Classical.choose_spec ((hG.1 t.1 t.2).1)
  let F : Set (Set (Word (Option α) I)) :=
    Set.range (fun t : {T // T ∈ G} => Set.range (liftSpace (W t)))
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro T ⟨t, rfl⟩
    exact ⟨liftSpace (W t), rfl⟩
  · rintro T ⟨t, rfl⟩ x ⟨v, rfl⟩
    apply liftSpace_subset hD
    intro u
    apply (hG.1 t.1 t.2).2
    rw [hw t]
    exact ⟨u, rfl⟩
  · rintro T ⟨t, rfl⟩ U ⟨s, rfl⟩ hne
    have hts : t.1 ≠ s.1 := by
      intro h
      exact hne (congrArg (fun t => Set.range (liftSpace (W t))) (Subtype.ext h))
    have hj := hG.2 t.1 t.2 s.1 s.2 hts
    rw [Set.disjoint_left]
    rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    apply liftSpace_disjoint β (W s) (W t) _ v u hv
    intro w z he
    exact (Set.disjoint_left.mp hj) (by rw [hw t]; exact ⟨z, rfl⟩)
      (by rw [hw s, ← he]; exact ⟨w, rfl⟩)
  · apply le_trans _ (hsmall (uncovered D₀ G) hfree)
    apply mean_mono
    intro u
    by_cases h : embedOld u ∈ Residual D F
    · have hnot : u ∈ uncovered D₀ G := by
        refine ⟨h.1, ?_⟩
        intro T hT hu
        let t : {T // T ∈ G} := ⟨T, hT⟩
        have hmem : u ∈ Set.range (W t) := (hw t) ▸ hu
        obtain ⟨v, hv⟩ := hmem
        apply h.2
        refine ⟨Set.range (liftSpace (W t)), ⟨t, rfl⟩, embedOld v, ?_⟩
        rw [liftSpace_old, hv]
      simp [indicator, h, hnot]
    · simp only [indicator, if_neg h]; exact indicator_nonneg _

set_option maxHeartbeats 1600000 in
/-- Conditioning a uniform point on the range of an injection yields the
uniform distribution on its domain. -/
theorem prob_on_range {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : Y → X) (hf : Function.Injective f) (P : X → Prop) :
    prob (fun x => P x ∧ x ∈ Set.range f) =
      prob (fun x => x ∈ Set.range f) * prob (fun y => P (f y)) := by
  classical
  have hn : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  have he : (∑ x, indicator (x ∈ Set.range f)) = (Fintype.card Y : ℝ) := by
    have h := sum_range_indicator f hf (fun _ => True)
    simpa [Set.mem_range, indicator, nsmul_eq_mul] using h
  unfold prob mean
  rw [he]
  change ((∑ x, indicator (P x ∧ ∃ y, f y = x)) / _) = _
  rw [sum_range_indicator f hf]
  field_simp


set_option maxHeartbeats 1600000 in
/-- A fixed right word concatenated to a subspace. -/
def fixRight (W : Subspace η A I) (y : Word A J) : Subspace η A (I ⊕ J) where
  idxFun := Sum.elim W.idxFun (fun j => Sum.inl (y j))
  proper e := by
    obtain ⟨i, hi⟩ := W.proper e
    exact ⟨Sum.inl i, hi⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem fixRight_apply (W : Subspace η A I) (y : Word A J) (u : Word A η) :
    fixRight W y u = Sum.elim (W u) y := by
  funext i
  cases i <;> rfl

def leftCylinder (y : Word A J) (T : Set (Word A I)) : Set (Word A (I ⊕ J)) :=
  {w | (fun i => w (Sum.inl i)) ∈ T ∧ (fun j => w (Sum.inr j)) = y}

def rightCylinder (x : Word A I) (T : Set (Word A J)) : Set (Word A (I ⊕ J)) :=
  {w | (fun i => w (Sum.inl i)) = x ∧ (fun j => w (Sum.inr j)) ∈ T}

def pasteLeft (F : Word A J → Set (Set (Word A I))) : Set (Set (Word A (I ⊕ J))) :=
  {U | ∃ y T, T ∈ F y ∧ U = leftCylinder y T}

def pasteRight (F : Word A I → Set (Set (Word A J))) : Set (Set (Word A (I ⊕ J))) :=
  {U | ∃ x T, T ∈ F x ∧ U = rightCylinder x T}

set_option maxHeartbeats 1600000 in
@[simp] theorem covered_pasteLeft (F : Word A J → Set (Set (Word A I)))
    (x : Word A I) (y : Word A J) :
    Covered (pasteLeft F) (Sum.elim x y) ↔ Covered (F y) x := by
  constructor
  · rintro ⟨U, ⟨v,T,hT,rfl⟩, h⟩
    change x ∈ T ∧ y = v at h
    exact ⟨T, h.2 ▸ hT, h.1⟩
  · rintro ⟨T,hT,hx⟩
    exact ⟨leftCylinder y T, ⟨y,T,hT,rfl⟩, hx, rfl⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem covered_pasteRight (F : Word A I → Set (Set (Word A J)))
    (x : Word A I) (y : Word A J) :
    Covered (pasteRight F) (Sum.elim x y) ↔ Covered (F x) y := by
  constructor
  · rintro ⟨U, ⟨v,T,hT,rfl⟩, h⟩
    change x = v ∧ y ∈ T at h
    exact ⟨T, h.1 ▸ hT, h.2⟩
  · rintro ⟨T,hT,hy⟩
    exact ⟨rightCylinder x T, ⟨x,T,hT,rfl⟩, rfl, hy⟩

set_option maxHeartbeats 1600000 in
theorem packing_pasteLeft {D : Set (Word A (I ⊕ J))}
    {F : Word A J → Set (Set (Word A I))}
    (hF : ∀ y, PackingFamily η {x | Sum.elim x y ∈ D} (F y)) :
    PackingFamily η D (pasteLeft F) := by
  constructor
  · rintro U ⟨y,T,hT,rfl⟩
    obtain ⟨W,rfl⟩ := (hF y).tile T hT
    refine ⟨fixRight W y, ?_⟩
    ext w
    constructor
    · rintro ⟨⟨u,hu⟩,hy⟩
      refine ⟨u, ?_⟩
      rw [fixRight_apply]
      funext i
      cases i with
      | inl i => exact congrFun hu i
      | inr j => exact (congrFun hy j).symm
    · rintro ⟨u,rfl⟩
      simp only [fixRight_apply, leftCylinder, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      exact ⟨⟨u,rfl⟩, trivial⟩
  · rintro U ⟨y,T,hT,rfl⟩ w ⟨hw, hy⟩
    have h := (hF y).inside T hT hw
    change Sum.elim (fun i => w (Sum.inl i)) y ∈ D at h
    convert h using 1
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact congrFun hy j
  · rintro U ⟨y,T,hT,rfl⟩ V ⟨z,S,hS,rfl⟩ hne
    rw [Set.disjoint_left]
    rintro w ⟨ht,hy⟩ ⟨hs,hz⟩
    have h : y = z := hy.symm.trans hz
    rw [← h] at hS hne
    exact (Set.disjoint_left.mp ((hF y).disjoint T hT S hS
      (fun he => hne (congrArg (leftCylinder y) he)))) ht hs

set_option maxHeartbeats 1600000 in
theorem packing_pasteRight {D : Set (Word A (I ⊕ J))}
    {F : Word A I → Set (Set (Word A J))}
    (hF : ∀ x, PackingFamily η {y | Sum.elim x y ∈ D} (F x)) :
    PackingFamily η D (pasteRight F) := by
  constructor
  · rintro U ⟨x,T,hT,rfl⟩
    obtain ⟨W,rfl⟩ := (hF x).tile T hT
    refine ⟨fixLeft x W, ?_⟩
    ext w
    constructor
    · rintro ⟨hx,⟨u,hu⟩⟩
      refine ⟨u, ?_⟩
      rw [fixLeft_apply]
      funext i
      cases i with
      | inl i => exact (congrFun hx i).symm
      | inr j => exact congrFun hu j
    · rintro ⟨u,rfl⟩
      simp only [fixLeft_apply, rightCylinder, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      exact ⟨trivial,⟨u,rfl⟩⟩
  · rintro U ⟨x,T,hT,rfl⟩ w ⟨hx, hw⟩
    have h := (hF x).inside T hT hw
    change Sum.elim x (fun j => w (Sum.inr j)) ∈ D at h
    convert h using 1
    funext i
    cases i with
    | inl i => exact congrFun hx i
    | inr j => rfl
  · rintro U ⟨x,T,hT,rfl⟩ V ⟨z,S,hS,rfl⟩ hne
    rw [Set.disjoint_left]
    rintro w ⟨hx,ht⟩ ⟨hz,hs⟩
    have h : x = z := hx.symm.trans hz
    rw [← h] at hS hne
    exact (Set.disjoint_left.mp ((hF x).disjoint T hT S hS
      (fun he => hne (congrArg (rightCylinder x) he)))) ht hs


set_option maxHeartbeats 1600000 in
/-- One step of the first-pure-block algorithm. The packing is chosen as a
function of the section itself, so identical sections get identical tiles. -/
theorem packing_step {η α I J : Type*} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] (β : α) {δ e : ℝ} (he : 0 ≤ e)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    (htail : ∀ R : Set (Word (Option α) J), Insensitive β R →
      ∃ G, PackingFamily η R G ∧ density (Residual R G) ≤ e)
    (D : Set (Word (Option α) (I ⊕ J))) (hD : Insensitive β D) :
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤
      prob (fun x : Word (Option α) I => x ∈ Set.range (embedOld : Word α I → _)) * δ +
      (1 - prob (fun x : Word (Option α) I => x ∈ Set.range (embedOld : Word α I → _))) * e := by
  classical
  let Pure (x : Word (Option α) I) := x ∈ Set.range (embedOld : Word α I → _)
  let sectionL (y : Word (Option α) J) : Set (Word (Option α) I) :=
    {x | Sum.elim x y ∈ D}
  have hex (R : Set (Word (Option α) I)) :
      ∃ F, Insensitive β R → PackingFamily η R F ∧
        prob (fun u : Word α I => embedOld u ∈ Residual R F) ≤ δ := by
    by_cases h : Insensitive β R
    · obtain ⟨F,hF⟩ := one_block_packing β R h hsmall
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun hh => (h hh).elim⟩
  choose select hs using hex
  have hins (y : Word (Option α) J) : Insensitive β (sectionL y) := by
    intro x x' h
    apply hD
    funext c
    cases c with
    | inl i => exact congrFun h i
    | inr j => rfl
  let F₁ := pasteLeft (fun y => select (sectionL y))
  have hF₁ : PackingFamily η D F₁ :=
    packing_pasteLeft (fun y => (hs _ (hins y)).1)
  let D₁ := Residual D F₁
  let sectionR (x : Word (Option α) I) : Set (Word (Option α) J) :=
    {y | Sum.elim x y ∈ D₁}
  have hinsR (x : Word (Option α) I) : Insensitive β (sectionR x) := by
    have hh := residual_tail_insensitive β D hD
      (fun R => {v | Covered (select R) v}) x
    convert hh using 1
    ext y
    simp [sectionR, D₁, Residual, F₁, sectionL]
  choose selectR hsR using htail
  let G (x : Word (Option α) I) := if Pure x then ∅ else selectR (sectionR x) (hinsR x)
  have hG (x : Word (Option α) I) : PackingFamily η (sectionR x) (G x) := by
    by_cases hp : Pure x
    · simpa [G,hp] using packing_empty η (sectionR x)
    · simpa [G,hp] using (hsR (sectionR x) (hinsR x)).1
  let F₂ := pasteRight G
  let E := Residual D₁ F₂
  refine ⟨F₁ ∪ F₂, packing_union hF₁ (packing_pasteRight hG), ?_⟩
  rw [residual_union]
  have hleft (y : Word (Option α) J) :
      prob (fun x => Sum.elim x y ∈ E ∧ Pure x) ≤ δ * prob Pure := by
    rw [prob_on_range embedOld embedOld_injective (fun x => Sum.elim x y ∈ E), mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg Pure)
    apply le_trans _ (hs _ (hins y)).2
    apply mean_mono
    intro u
    by_cases h : Sum.elim (embedOld u) y ∈ E
    · have hmem : embedOld u ∈ Residual (sectionL y) (select (sectionL y)) := by
        have h₁ : Sum.elim (embedOld u) y ∈ D₁ := h.1
        exact ⟨h₁.1, fun hc => h₁.2 ((covered_pasteLeft _ _ _).mpr hc)⟩
      simp [indicator,h,hmem]
    · rw [show indicator (Sum.elim (embedOld u) y ∈ E) = 0 by simp [indicator,h]]
      exact indicator_nonneg _
  have hright (x : Word (Option α) I) (hp : ¬ Pure x) :
      prob (fun y => Sum.elim x y ∈ E) ≤ e := by
    have hh := (hsR (sectionR x) (hinsR x)).2
    convert hh using 1
    unfold density prob
    congr 1
    funext y
    congr 1
    apply propext
    simp [E, Residual, F₂, sectionR, G, hp]
  have h := block_error_from_sections Pure (fun x y => Sum.elim x y ∈ E) he hleft hright
  change density E ≤ _
  unfold density prob at h ⊢
  let equiv := (Equiv.sumArrowEquivProdArrow I J (Option α)).symm
  rw [← mean_equiv equiv (fun w => indicator (w ∈ E))]
  exact h


set_option maxHeartbeats 1600000 in
/-- Coordinate permutations preserve tiles, disjointness and error. -/
theorem packing_reindex {η A I J : Type*} [Fintype A] [Nonempty A] [Fintype I] [Fintype J]
    (e : I ≃ J) (D : Set (Word A J)) {F : Set (Set (Word A I))}
    (hF : PackingFamily η {w | (e.arrowCongr (Equiv.refl A)) w ∈ D} F) :
    ∃ G, PackingFamily η D G ∧
      density (Residual D G) =
        density (Residual {w | (e.arrowCongr (Equiv.refl A)) w ∈ D} F) := by
  classical
  let f := e.arrowCongr (Equiv.refl A)
  let G := {U : Set (Word A J) | ∃ T ∈ F, U = f.symm ⁻¹' T}
  have hcover (w : Word A J) : Covered G w ↔ Covered F (f.symm w) := by
    constructor
    · rintro ⟨U,⟨T,hT,rfl⟩,hw⟩
      exact ⟨T,hT,hw⟩
    · rintro ⟨T,hT,hw⟩
      exact ⟨f.symm ⁻¹' T,⟨T,hT,rfl⟩,hw⟩
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro U ⟨T,hT,rfl⟩
    obtain ⟨W,rfl⟩ := hF.tile T hT
    let V : Subspace η A J := {
      idxFun j := W.idxFun (e.symm j)
      proper t := by obtain ⟨i,hi⟩ := W.proper t; exact ⟨e i, by simpa using hi⟩ }
    have hv (u : Word A η) : V u = f (W u) := by
      funext j
      rfl
    refine ⟨V, ?_⟩
    ext w
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u, by rw [hv,hu,Equiv.apply_symm_apply]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u, by rw [hv, Equiv.symm_apply_apply]⟩
  · rintro U ⟨T,hT,rfl⟩ w hw
    have hh := hF.inside T hT hw
    change f (f.symm w) ∈ D at hh
    rwa [f.apply_symm_apply] at hh
  · rintro U ⟨T,hT,rfl⟩ V ⟨S,hS,rfl⟩ hne
    rw [Set.disjoint_left]
    intro w hw hv
    exact (Set.disjoint_left.mp (hF.disjoint T hT S hS
      (fun he => hne (congrArg (fun T => f.symm ⁻¹' T) he)))) hw hv
  · unfold density prob
    rw [← mean_equiv f]
    congr 1
    funext w
    congr 1
    apply propext
    change (f w ∈ D ∧ ¬ Covered G (f w)) ↔ (f w ∈ D ∧ ¬ Covered F w)
    rw [hcover, f.symm_apply_apply]

set_option maxHeartbeats 1600000 in
theorem insensitive_reindex {α I J : Type*} (e : I ≃ J) (β : α)
    {D : Set (Word (Option α) J)} (hD : Insensitive β D) :
    Insensitive β {w | (e.arrowCongr (Equiv.refl (Option α))) w ∈ D} := by
  intro x y h
  apply hD
  funext j
  exact congrFun h (e.symm j)

noncomputable def pureProbability (α I : Type*) [Fintype α] [Fintype I] : ℝ :=
  prob (fun x : Word (Option α) I => x ∈ Set.range (embedOld : Word α I → _))

set_option maxHeartbeats 1600000 in
theorem pureProbability_pos (α I : Type*) [Fintype α] [Nonempty α] [Fintype I] :
    0 < pureProbability α I := by
  classical
  unfold pureProbability
  rw [prob_eq_card]
  apply div_pos _ (by positivity)
  have h : (Finset.univ.filter (fun x : Word (Option α) I =>
      x ∈ Set.range (embedOld : Word α I → _))).Nonempty :=
    ⟨embedOld (fun _ => Classical.arbitrary α), by simp⟩
  exact_mod_cast h.card_pos

set_option maxHeartbeats 1600000 in
/-- Prepending one block changes a uniform tail error e to pδ + (1-p)e.
Reindexing once here lets us use this both qualitatively and quantitatively. -/
theorem packing_extend {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    (β : α) {δ e : ℝ} (he : 0 ≤ e)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    {N : ℕ} (htail : ∀ (R : Type) [Fintype R], N ≤ Fintype.card R →
      ∀ S : Set (Word (Option α) R), Insensitive β S →
      ∃ G, PackingFamily η S G ∧ density (Residual S G) ≤ e)
    (J : Type) [Fintype J] (hj : N + Fintype.card I ≤ Fintype.card J)
    (D : Set (Word (Option α) J)) (hD : Insensitive β D) :
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤
      pureProbability α I * δ + (1 - pureProbability α I) * e := by
  classical
  let R := Fin (Fintype.card J - Fintype.card I)
  have hr : N ≤ Fintype.card R := by simp only [R,Fintype.card_fin]; omega
  have hcard : Fintype.card (I ⊕ R) = Fintype.card J := by
    simp only [Fintype.card_sum, Fintype.card_fin, R]
    omega
  let eqv := Fintype.equivOfCardEq hcard
  obtain ⟨F,hF,herr⟩ := packing_step β he hsmall (htail R hr) _ (insensitive_reindex eqv β hD)
  obtain ⟨G,hG,hGerr⟩ := packing_reindex eqv D hF
  refine ⟨G,hG, ?_⟩
  rw [hGerr]
  convert herr using 1
  · congr 1
    apply Subsingleton.elim
  · rfl

set_option maxHeartbeats 1600000 in
/-- Errors that work in all sufficiently large cubes, uniformly in the
identified letter and the insensitive set. -/
def admissibleErrors (α η : Type) [Fintype α] : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
    ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ e}

set_option maxHeartbeats 1600000 in
theorem improve_error {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    {δ e : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    (he : e ∈ admissibleErrors α η) :
    pureProbability α I * δ + (1 - pureProbability α I) * e ∈ admissibleErrors α η := by
  obtain ⟨he,N,htail⟩ := he
  have hp : pureProbability α I ≤ 1 := prob_le_one _
  refine ⟨add_nonneg (mul_nonneg (pureProbability_pos α I).le hδ)
    (mul_nonneg (sub_nonneg.mpr hp) he), N + Fintype.card I, ?_⟩
  intro J inst hj β
  exact packing_extend β he hsmall (fun R _ hr => htail R hr β) J hj

set_option maxHeartbeats 1600000 in
/-- An infimum argument avoids any iteration or choice of a number of blocks. -/
theorem inf_error_le {E : Set ℝ} (hE : E.Nonempty) (hb : BddBelow E)
    {p δ : ℝ} (hp : 0 < p) (hstep : ∀ e ∈ E, p * δ + (1-p) * e ∈ E) :
    sInf E ≤ δ := by
  by_contra! h
  have hgap := mul_pos hp (sub_pos.mpr h)
  obtain ⟨e,he,hclose⟩ := exists_lt_of_csInf_lt hE (lt_add_of_pos_right (sInf E) hgap)
  have hnew := csInf_le hb (hstep e he)
  linarith [mul_le_mul_of_nonneg_left (csInf_le hb he) hp.le]

set_option maxHeartbeats 1600000 in
/-- Lemma 3.3 in full: a uniform threshold depending only on the fixed
smaller-alphabet density bound, tile dimension and error. -/
theorem insensitive_tiling {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ ε/2) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ ε := by
  have hE : (admissibleErrors α η).Nonempty :=
    ⟨1, zero_le_one, 0, fun _ _ _ _ D _ => ⟨∅, packing_empty η D, prob_le_one _⟩⟩
  have hb : BddBelow (admissibleErrors α η) := ⟨0, fun _ he => he.1⟩
  have hu := inf_error_le hE hb (pureProbability_pos α I)
    (fun _ he => improve_error (half_pos hε).le hsmall he)
  obtain ⟨e,⟨_,N,hN⟩,hlt⟩ := exists_lt_of_csInf_lt hE (hu.trans_lt (half_lt_self hε))
  refine ⟨N, ?_⟩
  intro J inst hj β D hD
  obtain ⟨F,hF,herr⟩ := hN J hj β D hD
  exact ⟨F,hF,herr.trans hlt.le⟩

end DensityHalesJewett

/- BlockBounds.lean -/
/-! Finite bounds for packing in a prescribed number of blocks, and the
finite-block proof of the qualitative tiling theorem. -/

namespace DensityHalesJewett
open Combinatorics
noncomputable local instance blockDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- Recursive error estimate for the revised block proof. At each step a
pure block incurs error at most `δ`; the remaining mass is at most `1-p`. -/
theorem block_error_recursion {e : ℕ → ℝ} {p δ : ℝ}
    ( _hp : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (h0 : e 0 ≤ 1)
    (hstep : ∀ j, e (j+1) ≤ p * δ + (1-p) * e j) :
    ∀ j, e j ≤ δ + (1-p)^j := by
  intro j
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    calc
      e (j+1) ≤ p * δ + (1-p) * e j := hstep j
      _ ≤ p * δ + (1-p) * (δ + (1-p)^j) := by
        gcongr
      _ = δ + (1-p)^(j+1) := by rw [pow_succ]; ring

set_option maxHeartbeats 1600000 in
/-- Consequently the error can be made arbitrarily small with a fixed
positive probability of a pure block. -/
theorem enough_blocks {e : ℕ → ℝ} {p ε : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (h0 : e 0 ≤ 1)
    (hstep : ∀ j, e (j+1) ≤ p * (ε/2) + (1-p) * e j) : ∃ j, e j ≤ ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by linarith)
    (show 1-p < 1 by linarith)
  have hh := block_error_recursion hp.le hp1 (show 0 ≤ ε/2 by linarith) h0 hstep j
  exact ⟨j, by linarith⟩

set_option maxHeartbeats 1600000 in
/-- Iterate the actual packing construction on disjoint blocks of a fixed
size. The final coordinates can have arbitrary length. -/
theorem packing_blocks {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    (β : α) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    (j : ℕ) (J : Type) [Fintype J] (hj : j * Fintype.card I ≤ Fintype.card J)
    (D : Set (Word (Option α) J)) (hD : Insensitive β D) :
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤
      δ + (1 - pureProbability α I)^j := by
  classical
  induction j generalizing J with
  | zero =>
    exact ⟨∅, packing_empty η D, (prob_le_one _).trans (by simp; linarith)⟩
  | succ j ih =>
    rw [Nat.succ_mul] at hj
    have hp : pureProbability α I ≤ 1 := prob_le_one _
    have he := add_nonneg hδ (pow_nonneg (sub_nonneg.mpr hp) j)
    obtain ⟨G,hG,herr⟩ := packing_extend β he hsmall ih J hj D hD
    exact ⟨G,hG,herr.trans (by rw [pow_succ]; ring_nf; rfl)⟩

set_option maxHeartbeats 1600000 in
/-- The qualitative tiling theorem follows directly by choosing enough blocks. -/
theorem insensitive_tiling_by_blocks {η α I : Type} [Fintype α] [Nonempty α]
    [Fintype I] {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ ε/2) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε)
    (show 1 - pureProbability α I < 1 by linarith [pureProbability_pos α I])
  refine ⟨k * Fintype.card I, ?_⟩
  intro J inst hJ β D hD
  obtain ⟨F, hF, herr⟩ := packing_blocks β (half_pos hε).le hsmall k J hJ D hD
  exact ⟨F, hF, herr.trans (by linarith)⟩

end DensityHalesJewett

/- PartitionConstruction.lean -/
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance partitionDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- Turn the packing of actual sets into an indexed family of variable words. -/
theorem packing_to_partition {η α J : Type} [Fintype η] [Fintype α] [Fintype J]
    {F : Set (Set (Word (Option α) J))}
    (hF : PackingFamily η Set.univ F) {ε : ℝ} (he : density (Residual Set.univ F) ≤ ε) :
    ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
      Partition T ε ∧ ∀ t, Set.range (T t) ∈ F := by
  classical
  let K := {S // S ∈ F}
  let : Fintype K := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  let W (s : K) : Subspace η (Option α) J := Classical.choose (hF.tile s.1 s.2)
  have hw (s : K) : s.1 = Set.range (W s) := Classical.choose_spec (hF.tile s.1 s.2)
  let T := fun t => W (e t)
  refine ⟨_, T, ⟨?_, ?_⟩, ?_⟩
  · intro ⟨t,u⟩ ⟨s,v⟩ h
    change T t u = T s v at h
    have hts : t = s := by
      by_contra ht
      have hh := hF.disjoint (e t).1 (e t).2 (e s).1 (e s).2
        (fun heq => ht (e.injective (Subtype.ext heq)))
      rw [hw,hw] at hh
      exact (Set.disjoint_left.mp hh) ⟨u,rfl⟩ ⟨v,h.symm⟩
    subst s
    exact Prod.ext rfl (subspace_injective (T t) h)
  · have eq : (fun x : Word (Option α) J => ¬ ∃ z : Fin (Fintype.card K) × Word (Option α) η,
        T z.1 z.2 = x) = (fun x => x ∈ Residual Set.univ F) := by
      funext x
      apply propext
      simp only [Residual, Set.mem_ofPred_eq, Set.mem_univ, true_and, Covered]
      apply not_congr
      constructor
      · rintro ⟨⟨t,u⟩,rfl⟩
        exact ⟨(e t).1,(e t).2,by rw [hw]; exact ⟨u,rfl⟩⟩
      · rintro ⟨S,hS,hx⟩
        let s : K := ⟨S,hS⟩
        have hx' : x ∈ Set.range (W s) := (hw s) ▸ hx
        obtain ⟨u,rfl⟩ := hx'
        exact ⟨(e.symm s,u), by simp [T]⟩
    rw [eq]
    exact he
  · intro t
    rw [show Set.range (T t) = (e t).1 from (hw (e t)).symm]
    exact (e t).2

set_option maxHeartbeats 1600000 in
/-- Tile both an insensitive set and its complement. -/
theorem partition_one {η α J : Type} [Fintype η] [Fintype α] [Fintype J]
    (D : Set (Word (Option α) J)) {ε : ℝ}
    (hpos : ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ ε)
    (hneg : ∃ G, PackingFamily η Dᶜ G ∧ density (Residual Dᶜ G) ≤ ε) :
    ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J, Partition T (ε+ε) ∧
      ∀ t, (∀ u, T t u ∈ D) ∨ (∀ u, T t u ∉ D) := by
  classical
  obtain ⟨F,hF,heF⟩ := hpos
  obtain ⟨G,hG,heG⟩ := hneg
  have hf : PackingFamily η (Set.univ : Set (Word (Option α) J)) F :=
    ⟨hF.tile, fun _ _ _ _ => Set.mem_univ _, hF.disjoint⟩
  have hg : PackingFamily η (Residual Set.univ F) G := by
    refine ⟨hG.tile, ?_, hG.disjoint⟩
    intro S hS x hx
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨U,hU,hu⟩
    exact hG.inside S hS hx (hF.inside U hU hu)
  have he : density (Residual Set.univ (F ∪ G)) ≤ ε+ε := by
    apply le_trans _ (add_le_add heF heG)
    unfold density prob
    rw [← mean_add]
    apply mean_mono
    intro x
    by_cases h : x ∈ Residual Set.univ (F ∪ G)
    · have hnotF : ¬ Covered F x := fun ⟨S,hS,hx⟩ => h.2 ⟨S,Or.inl hS,hx⟩
      have hnotG : ¬ Covered G x := fun ⟨S,hS,hx⟩ => h.2 ⟨S,Or.inr hS,hx⟩
      by_cases hd : x ∈ D
      · have hh : x ∈ Residual D F := ⟨hd,hnotF⟩
        by_cases h' : x ∈ Residual Dᶜ G <;> simp [indicator,h,hh,h']
      · have hh : x ∈ Residual Dᶜ G := ⟨hd,hnotG⟩
        by_cases h' : x ∈ Residual D F <;> simp [indicator,h,hh,h']
    · rw [show indicator (x ∈ Residual Set.univ (F ∪ G)) = 0 by simp [indicator,h]]
      exact add_nonneg (indicator_nonneg _) (indicator_nonneg _)
  obtain ⟨n,T,hT,hmem⟩ := packing_to_partition (packing_union hf hg) he
  refine ⟨n,T,hT,?_⟩
  intro t
  rcases hmem t with ht | ht
  · exact Or.inl (fun u => hF.inside _ ht ⟨u,rfl⟩)
  · exact Or.inr (fun u => hG.inside _ ht ⟨u,rfl⟩)


set_option maxHeartbeats 1600000 in
/-- Refine each tile independently, adding the two errors. The use of
equally-sized parameter cubes is built into the numerical tiling bound. -/
theorem partition_refine {η ζ α J : Type} [Fintype η] [Fintype ζ] [Fintype α] [Fintype J]
    {n : ℕ} (T : Fin n → Subspace η (Option α) J) {ε δ : ℝ} (hT : Partition T ε)
    (hδ : 0 ≤ δ) (m : Fin n → ℕ)
    (U : ∀ t, Fin (m t) → Subspace ζ (Option α) η)
    (hU : ∀ t, Partition (U t) δ) :
    ∃ k : ℕ, ∃ V : Fin k → Subspace ζ (Option α) J,
      Partition V (δ+ε) ∧ ∀ v, ∃ t i, V v = composeSpace (T t) (U t i) := by
  classical
  let K := Σ t : Fin n, Fin (m t)
  let e := (Fintype.equivFin K).symm
  let V := fun v => composeSpace (T (e v).1) (U (e v).1 (e v).2)
  have heval (v : Fin (Fintype.card K)) (u : Word (Option α) ζ) :
      V v u = T (e v).1 (U (e v).1 (e v).2 u) := composeSpace_apply _ _ _
  refine ⟨_, V, ⟨?_, ?_⟩, ?_⟩
  · intro ⟨v,u⟩ ⟨w,z⟩ h
    change V v u = V w z at h
    rw [heval,heval] at h
    have hh := hT.injective (a₁ := ((e v).1, U (e v).1 (e v).2 u))
      (a₂ := ((e w).1, U (e w).1 (e w).2 z)) h
    have ht : (e v).1 = (e w).1 := congrArg Prod.fst hh
    have htu : U (e v).1 (e v).2 u = U (e w).1 (e w).2 z := congrArg Prod.snd hh
    have haux (a b : K) (u z : Word (Option α) ζ) (ha : a.1 = b.1)
        (hb : U a.1 a.2 u = U b.1 b.2 z) : a = b ∧ u = z := by
      rcases a with ⟨a,i⟩
      rcases b with ⟨b,j⟩
      dsimp at ha hb
      subst b
      have hh := (hU a).injective (a₁ := (i,u)) (a₂ := (j,z)) hb
      exact ⟨congrArg (Sigma.mk a) (congrArg Prod.fst hh), congrArg Prod.snd hh⟩
    obtain ⟨hv,hu⟩ := haux _ _ _ _ ht htu
    exact Prod.ext (e.injective hv) hu
  · let C (x : Word (Option α) J) := ¬ ∃ z : Fin (Fintype.card K) × Word (Option α) ζ,
      V z.1 z.2 = x
    have hlocal (t : Fin n) : mean (fun u : Word (Option α) η => indicator (C (T t u))) ≤ δ := by
      apply le_trans _ (hU t).error
      apply mean_mono
      intro u
      by_cases h : C (T t u)
      · have hn : ¬ ∃ z : Fin (m t) × Word (Option α) ζ, U t z.1 z.2 = u := by
          rintro ⟨⟨i,z⟩,hz⟩
          apply h
          refine ⟨(e.symm ⟨t,i⟩,z),?_⟩
          rw [heval,e.apply_symm_apply,hz]
        simp [indicator,h,hn]
      · rw [show indicator (C (T t u)) = 0 by simp [indicator,h]]
        exact indicator_nonneg _
    have hb := tiling_bound (fun z : Fin n × Word (Option α) η => T z.1 z.2)
      hT.injective C (fun _ => False) hδ (fun _ _ h => h)
      (fun _ => Or.inr fun _ h => h) hlocal hT.error
    have hf : prob (fun _ : Word (Option α) J => False) = 0 := by
      simp [prob,indicator]
    rw [hf,sub_zero,mul_one] at hb
    exact hb
  · intro v
    exact ⟨(e v).1,(e v).2,rfl⟩


set_option maxHeartbeats 1600000 in
/-- The smaller-alphabet multidimensional density hypothesis, stated without
any reference to a theorem from mathlib. -/
def SmallSubspaces (α : Type) [Fintype α] : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ t : ℕ,
    ∀ S : Set (Word α (Fin t)), SubspaceFree (Fin d) S → density S ≤ ε

set_option maxHeartbeats 1600000 in
theorem partition_single_from_small {α η I : Type} [Fintype α] [Nonempty α]
    [Fintype η] [Fintype I] {ε : ℝ} (he : 0 < ε)
    (ht : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ ε/2/2) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t, (∀ u, T t u ∈ D) ∨ (∀ u, T t u ∉ D) := by
  obtain ⟨N,hN⟩ := insensitive_tiling_by_blocks (η := η) (α := α) (I := I)
    (show 0 < ε/2 by linarith) ht
  refine ⟨N,?_⟩
  intro J inst hJ β D hD
  obtain ⟨n,T,hT,hconst⟩ := partition_one (η := η) (α := α) (J := J) (ε := ε/2) D
    (hN J hJ β D hD) (hN J hJ β Dᶜ (insensitive_compl hD))
  rw [show ε/2+ε/2 = ε by ring] at hT
  exact ⟨n,T,hT,hconst⟩

set_option maxHeartbeats 1600000 in
theorem partition_single_available {α : Type} [Fintype α] [Nonempty α]
    (hs : SmallSubspaces α) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t, (∀ u, T t u ∈ D) ∨ (∀ u, T t u ∉ D) := by
  obtain ⟨t,ht⟩ := hs d (ε/2/2) (by linarith)
  apply partition_single_from_small (I := Fin t) he
  intro S hS
  convert ht S hS using 1
  congr 1
  apply Subsingleton.elim

set_option maxHeartbeats 1600000 in
/-- Lemma 3.4: simultaneous partitioning. Induct on the list of letters and
choose the intermediate tile dimension before the ambient dimension. -/
theorem partition_list {α : Type} [Fintype α] [Nonempty α]
    (hs : SmallSubspaces α) (bs : List α) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ D : α → Set (Word (Option α) J), (∀ β ∈ bs, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t β, β ∈ bs →
          (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β) := by
  classical
  induction bs generalizing d ε with
  | nil =>
    obtain ⟨N,hN⟩ := partition_single_available hs d he
    refine ⟨N,?_⟩
    intro J inst hJ D hD
    obtain ⟨n,T,hT,_⟩ := hN J hJ (Classical.arbitrary α) Set.univ (by
      intro x y _; simp)
    exact ⟨n,T,hT,by simp⟩
  | cons β bs ih =>
    obtain ⟨h,hh⟩ := partition_single_available hs d (show 0 < ε/2 by linarith)
    obtain ⟨N,hN⟩ := ih h (show 0 < ε/2 by linarith)
    refine ⟨N,?_⟩
    intro J inst hJ D hD
    obtain ⟨n,T,hT,hconst⟩ := hN J hJ D (fun γ hγ => hD γ (List.mem_cons_of_mem _ hγ))
    have hlocal (t : Fin n) : ∃ m : ℕ, ∃ U : Fin m → Subspace (Fin d) (Option α) (Fin h),
        Partition U (ε/2) ∧ ∀ i, (∀ u, T t (U i u) ∈ D β) ∨
          (∀ u, T t (U i u) ∉ D β) :=
      hh (Fin h) (by simp) β {v | T t v ∈ D β}
        (insensitive_pullback (T t) (hD β (by simp)))
    choose m U hU hUc using hlocal
    obtain ⟨k,V,hV,hVc⟩ := partition_refine T hT (show 0 ≤ ε/2 by linarith) m U hU
    rw [show ε/2+ε/2 = ε by ring] at hV
    refine ⟨k,V,hV,?_⟩
    intro v γ hγ
    obtain ⟨t,i,hvi⟩ := hVc v
    rw [hvi]
    rcases List.mem_cons.mp hγ with rfl | hm
    · simpa only [composeSpace_apply] using hUc t i
    · rcases hconst t γ hm with hp | hn
      · exact Or.inl (fun u => by simpa only [composeSpace_apply] using hp (U t i u))
      · exact Or.inr (fun u => by simpa only [composeSpace_apply] using hn (U t i u))

set_option maxHeartbeats 1600000 in
theorem partition_all {α : Type} [Fintype α] [Nonempty α]
    (hs : SmallSubspaces α) (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ D : α → Set (Word (Option α) J), (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace (Fin d) (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β) := by
  classical
  obtain ⟨N,hN⟩ := partition_list hs (Finset.univ : Finset α).toList d he
  refine ⟨N,?_⟩
  intro J inst hJ D hD
  obtain ⟨n,T,hT,hconst⟩ := hN J hJ D (fun β _ => hD β)
  exact ⟨n,T,hT,fun t β => hconst t β (by simp)⟩

end DensityHalesJewett

/- Reindex.lean -/
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance completionDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- Reindex both the variable positions and the coordinates of a subspace. -/
def reindexSpace (e : I ≃ J) (f : η ≃ ζ) (W : Subspace η α I) : Subspace ζ α J where
  idxFun j := (W.idxFun (e.symm j)).map id f
  proper z := by
    obtain ⟨i,hi⟩ := W.proper (f.symm z)
    exact ⟨e i, by simp [hi]⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem reindexSpace_apply (e : I ≃ J) (f : η ≃ ζ) (W : Subspace η α I)
    (u : Word α ζ) (i : I) :
    reindexSpace e f W u (e i) = W (fun v => u (f v)) i := by
  simp only [Subspace.coe_apply, reindexSpace, Equiv.symm_apply_apply]
  cases W.idxFun i <;> rfl

def reindexLine (e : I ≃ J) (L : Line α I) : Line α J where
  idxFun j := L.idxFun (e.symm j)
  proper := by
    obtain ⟨i,hi⟩ := L.proper
    exact ⟨e i, by simpa using hi⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem reindexLine_apply (e : I ≃ J) (L : Line α I) (a : α) (j : J) :
    reindexLine e L a j = L a (e.symm j) := rfl

set_option maxHeartbeats 1600000 in
theorem subspaceFree_reindex (e : I ≃ J) (f : η ≃ ζ) {A : Set (Word α J)}
    (hA : SubspaceFree ζ A) : SubspaceFree η {w : Word α I | (e.arrowCongr (Equiv.refl α)) w ∈ A} := by
  intro W hW
  apply hA (reindexSpace e f W)
  intro u
  have hh := hW (fun v => u (f v))
  change (e.arrowCongr (Equiv.refl α)) (W (fun v => u (f v))) ∈ A at hh
  convert hh using 1
  funext j
  have h := reindexSpace_apply e f W u (e.symm j)
  simpa using h

set_option maxHeartbeats 1600000 in
/-- Transport a uniform density bound to equivalent coordinate/direction types. -/
theorem subspace_bound_reindex {α I J η ζ : Type*} [Fintype α] [Fintype I] [Fintype J]
    (e : I ≃ J) (f : η ≃ ζ) {ε : ℝ}
    (h : ∀ A : Set (Word α I), SubspaceFree η A → density A ≤ ε)
    (B : Set (Word α J)) (hB : SubspaceFree ζ B) : density B ≤ ε := by
  let g := e.arrowCongr (Equiv.refl α)
  let A : Set (Word α I) := {w | g w ∈ B}
  have hh := h A (subspaceFree_reindex e f hB)
  have he : density A = density B := mean_equiv g (fun w => indicator (w ∈ B))
  rwa [he] at hh

end DensityHalesJewett

/- Completion.lean -/
namespace DensityHalesJewett
open Combinatorics
open scoped BigOperators
noncomputable local instance completion2DecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
theorem density_fintype_irrel {X : Type*} (i j : Fintype X) (A : Set X) :
    @density X i A = @density X j A := by
  have h : i = j := Subsingleton.elim _ _
  subst j
  rfl

set_option maxHeartbeats 1600000 in
/-- A zero-dimensional subspace consists of an arbitrary single point. -/
theorem subspaceFree_zero_empty {α I : Type*} (A : Set (Word α I))
    (hA : SubspaceFree (Fin 0) A) : A = ∅ := by
  ext w
  constructor
  · intro hw
    let W : Subspace (Fin 0) α I := ⟨fun i => Sum.inl (w i), fun e => Fin.elim0 e⟩
    exact (hA W (fun u => by
      have hh : W u = w := by funext i; rfl
      rwa [hh])).elim
  · simp

set_option maxHeartbeats 1600000 in
/-- The recurrence after coordinate and direction reindexing. -/
theorem multidim_reindexed {α I J K η ζ : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype K] (e : I ⊕ J ≃ K) (f : Unit ⊕ η ≃ ζ)
    {a b : ℝ} (ha : 0 ≤ a)
    (hline : ∀ B : Set (Word α I), LineFree B → density B ≤ a)
    (hspace : ∀ B : Set (Word α J), SubspaceFree η B → density B ≤ b) :
    ∀ B : Set (Word α K), SubspaceFree ζ B →
      density B ≤ a + (Fintype.card (Line α I) : ℝ) / Fintype.card (Word α I) * b := by
  apply subspace_bound_reindex e f
  intro B hB
  have hh := multidimensional_step (η := η) (a := a) (b := b) hB ha hline hspace
  refine le_trans ?_ hh
  exact (density_fintype_irrel _ _ B).le

set_option maxHeartbeats 1600000 in
/-- Observation 2.1: discharge the smaller-alphabet multidimensional
density hypothesis from the vanishing one-dimensional extremal infimum. -/
theorem smallSubspaces_of_inf_zero (α : Type) [Fintype α] [Nonempty α]
    (hzero : extremalInf α = 0) : SmallSubspaces α := by
  classical
  intro d
  induction d with
  | zero =>
    intro ε hε
    refine ⟨0, ?_⟩
    intro S hS
    rw [subspaceFree_zero_empty S hS]
    simp [density,prob,indicator]
    exact hε.le
  | succ d ih =>
    intro ε hε
    obtain ⟨s,hs⟩ := exists_near_inf α (show 0 < ε/2 by linarith)
    rw [hzero,zero_add] at hs
    let I := Fin (s+1)
    let l : ℝ := (Fintype.card (Line α I) : ℝ) / Fintype.card (Word α I)
    have hl : 0 ≤ l := by dsimp [l]; positivity
    have hδ : 0 < ε / (2*(l+1)) := by positivity
    obtain ⟨t,ht⟩ := ih (ε / (2*(l+1))) hδ
    let J := Fin t
    have hline (B : Set (Word α I)) (hB : LineFree B) : density B ≤ ε/2 :=
      by
        have hh := (density_le_extremal (α := α) (ι := I) hB).trans hs.le
        exact (density_fintype_irrel _ _ B).le.trans hh
    have hspace (B : Set (Word α J)) (hB : SubspaceFree (Fin d) B) :
        density B ≤ ε / (2*(l+1)) := ht B hB
    let K := Fin (Fintype.card I + Fintype.card J)
    let e : I ⊕ J ≃ K := Fintype.equivOfCardEq (by simp [K])
    let f : Unit ⊕ Fin d ≃ Fin (d+1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
    have h₀ := multidim_reindexed (α := α) e f (a := ε/2) (b := ε/(2*(l+1)))
      (show 0 ≤ ε/2 by linarith)
    have h := h₀ (by intro S hS; convert hline S hS using 1; congr 1; apply Subsingleton.elim)
      (by intro S hS; convert hspace S hS using 1; congr 1; apply Subsingleton.elim)
    refine ⟨Fintype.card I + Fintype.card J, ?_⟩
    intro B hB
    have hh := h B hB
    have hbound : ε/2 + l * (ε/(2*(l+1))) ≤ ε := by
      have hd : 0 < 2*(l+1) := by positivity
      have h' : l * (ε/(2*(l+1))) ≤ ε/2 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hd).mpr
        nlinarith
      linarith
    have hh' := hh.trans (show _ ≤ ε by
      simpa only [l, ← Nat.card_eq_fintype_card] using hbound)
    refine le_trans ?_ hh'
    exact (density_fintype_irrel _ _ B).le

end DensityHalesJewett

/- RandomBlocks.lean -/
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance randomDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
/-- Splitting off one coordinate of an independently sampled tuple. -/
noncomputable def splitBlocks {I : Type*} (i : I) (U : Type*) :
    (I → U) ≃ (({j : I // j ≠ i} → U) × U) where
  toFun X := (fun j => X j, X i)
  invFun p j := if h : j = i then p.2 else p.1 ⟨j,h⟩
  left_inv := by
    intro X
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv := by
    intro p
    apply Prod.ext
    · funext j; simp [j.2]
    · simp

set_option maxHeartbeats 1600000 in
@[simp] theorem splitBlocks_join_at {I U : Type*} (i : I) (Y : {j : I // j ≠ i} → U) (x : U) :
    (splitBlocks i U).symm (Y,x) i = x := by simp [splitBlocks]

set_option maxHeartbeats 1600000 in
@[simp] theorem splitBlocks_join_other {I U : Type*} (i : I) (Y : {j : I // j ≠ i} → U) (x : U)
    (j : {j : I // j ≠ i}) : (splitBlocks i U).symm (Y,x) j = Y j := by
  simp [splitBlocks,j.2]

set_option maxHeartbeats 1600000 in
/-- Averaging over the selected block and the remaining blocks is exactly
the uniform average over the full tuple. -/
theorem prob_split_blocks {I U R : Type*} [Fintype I] [Fintype U] [Fintype R]
    (i : I) (P : R → (I → U) → Prop) :
    prob (fun rx : R × (I → U) => P rx.1 rx.2) =
      mean (fun Y : {j : I // j ≠ i} → U =>
        prob (fun rx : R × U => P rx.1 ((splitBlocks i U).symm (Y,rx.2)))) := by
  classical
  unfold prob
  let e := (Equiv.refl R).prodCongr (splitBlocks i U).symm
  rw [← mean_equiv e]
  change mean (fun p : R × (({j : I // j ≠ i} → U) × U) =>
    indicator (P p.1 ((splitBlocks i U).symm p.2))) = _
  calc
    _ = mean (fun r : R => mean (fun Y : {j : I // j ≠ i} → U =>
          mean (fun x : U => indicator (P r ((splitBlocks i U).symm (Y,x)))))) := by
      rw [mean_prod (fun (r : R) p => indicator (P r ((splitBlocks i U).symm p)))]
      congr 1
      funext r
      exact mean_prod (fun Y x => indicator (P r ((splitBlocks i U).symm (Y,x))))
    _ = mean (fun Y : {j : I // j ≠ i} → U => mean (fun r : R =>
          mean (fun x : U => indicator (P r ((splitBlocks i U).symm (Y,x)))))) :=
      mean_comm _
    _ = _ := by
      congr 1
      funext Y
      exact (mean_prod (fun (r : R) (x : U) => indicator (P r ((splitBlocks i U).symm (Y,x))))).symm

set_option maxHeartbeats 1600000 in
/-- For fixed blocks, expansion is a variable word. Its initial coordinates
witness properness even when a block contains no copies of the new letter. -/
def expandSpace {α I J : Type*} (X : I → Word (Option α) J) :
    Subspace I (Option α) (I ⊕ I × J) where
  idxFun := Sum.elim Sum.inr fun jk =>
    match X jk.1 jk.2 with
    | none => Sum.inr jk.1
    | some a => Sum.inl (some a)
  proper i := ⟨Sum.inl i, rfl⟩

set_option maxHeartbeats 1600000 in
@[simp] theorem expandSpace_apply {α I J : Type*} (X : I → Word (Option α) J)
    (u : Word (Option α) I) : expandSpace X u = expand X u := by
  funext c
  rcases c with j | ⟨j,k⟩
  · rfl
  · cases h : X j k <;> simp [expandSpace, expand, Subspace.coe_apply, h]

set_option maxHeartbeats 1600000 in
/-- With the input and all other blocks fixed, leave exactly block i free. -/
noncomputable def varyBlock {α I J : Type*} (i : I)
    (Y : {j : I // j ≠ i} → Word (Option α) J) (u : Word (Option α) I) :
    Subspace J (Option α) (I ⊕ I × J) where
  idxFun := Sum.elim (fun j => Sum.inl (u j)) fun jk =>
    if h : jk.1 = i then Sum.inr jk.2
    else Sum.inl (collapse (u jk.1) (Y ⟨jk.1,h⟩ jk.2))
  proper k := ⟨Sum.inr (i,k), by simp⟩

set_option maxHeartbeats 1600000 in
/-- On the selected block the only dependence on x is through the substitution
at the input letter. At the new letter this substitution is the identity. -/
theorem expand_vary {α I J : Type*} (i : I) (Y : {j : I // j ≠ i} → Word (Option α) J)
    (u : Word (Option α) I) (x : Word (Option α) J) :
    expand ((splitBlocks i _).symm (Y,x)) u = varyBlock i Y u (collapseWord (u i) x) := by
  funext c
  rcases c with j | ⟨j,k⟩
  · rfl
  · by_cases h : j = i
    · subst j
      simp [expand, varyBlock, Subspace.coe_apply, collapseWord]
    · have he := splitBlocks_join_other i Y x ⟨j,h⟩
      change (splitBlocks i _).symm (Y,x) j = Y ⟨j,h⟩ at he
      simp [expand, varyBlock, Subspace.coe_apply, h, he]

set_option maxHeartbeats 1600000 in
/-- Missing-point obstruction: a set disjoint from the intersection of
insensitive sets loses density in proportion to the size of that intersection,
provided its density on each tile is bounded. -/
theorem missing_line_estimate {α J η : Type} [Fintype α] [Nonempty α]
    [Fintype J] [Fintype η] {ρ ε : ℝ} (hcap : 0 ≤ ρ + ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (C : Word (Option α) J → Prop) (D : α → Set (Word (Option α) J))
    (hD : ∀ β, Insensitive β (D β))
    (hdisj : ∀ x, C x → ¬ (∀ β, x ∈ D β))
    (hden : ∀ W : Subspace η (Option α) J, density {u | C (W u)} ≤ ρ + ε) :
    prob C ≤ (ρ+ε) * (1 - prob (fun x => ∀ β, x ∈ D β)) + ε := by
  classical
  obtain ⟨n,T,hT,hconst⟩ := hpart D hD
  apply tiling_bound (fun z : Fin n × Word (Option α) η => T z.1 z.2)
    hT.injective _ _ hcap hdisj _ _ hT.error
  · intro t
    by_cases h : ∀ β, ∀ u, T t u ∈ D β
    · exact Or.inl fun u β => h β u
    · push Not at h
      obtain ⟨β,u,hu⟩ := h
      exact Or.inr fun v hv => hu ((hconst t β).resolve_right (fun hn => hn v (hv β)) u)
  · intro t
    simpa only [density, prob, Set.mem_ofPred_eq] using hden (T t)

set_option maxHeartbeats 1600000 in
/-- Fix a variable position of the line and all other blocks. Partition the
selected block by the old endpoint events. The new endpoint is a section
of the line-free set and cannot meet their intersection. -/
theorem conditional_line_bound {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε)
    (L : Line α I) (i : I) (hi : L.idxFun i = none)
    (Y : {j : I // j ≠ i} → Word (Option α) J) :
    prob (fun rx : R × Word (Option α) J =>
      ∀ a : α, expand ((splitBlocks i (Word (Option α) J)).symm (Y,rx.2))
        (fun k => some (L a k)) ∈ B rx.1) ≤ 3 * ε / ρ := by
  classical
  let X (x : Word (Option α) J) := (splitBlocks i _).symm (Y,x)
  let V (a : Option α) := varyBlock i Y (L.map some a)
  have hev (x : Word (Option α) J) (a : Option α) :
      expand (X x) (L.map some a) = V a (collapseWord a x) := by
    have ha : L.map some a i = a := by simp [Line.map, hi]
    rw [show X x = (splitBlocks i _).symm (Y,x) from rfl, expand_vary, ha]
  let C (r : R) (x : Word (Option α) J) := V none x ∈ B r
  let D (r : R) (β : α) : Set (Word (Option α) J) :=
    {x | V (some β) (collapseWord (some β) x) ∈ B r}
  let M (r : R) (x : Word (Option α) J) := ∀ β, x ∈ D r β
  have hdisj (r : R) (x : Word (Option α) J) (hc : C r x) (hm : M r x) : False := by
    apply lineFree_pullback (expandSpace (X x)) (hB r) (L.map some)
    intro a
    change expandSpace (X x) (L.map some a) ∈ B r
    rw [expandSpace_apply, hev]
    cases a with
    | none => rw [collapseWord_none]; exact hc
    | some β => exact hm β
  have hfix (r : R) : prob (C r) ≤ (ρ+ε) * (1 - prob (M r)) + ε := by
    apply missing_line_estimate (by linarith : 0 ≤ ρ + ε) hpart (C r) (D r)
      (fun β => insensitive_preimage β (V (some β)) (B r)) (hdisj r)
    intro W
    simpa only [C, composeSpace_apply, density, prob, Set.mem_ofPred_eq] using
      hden r (composeSpace (V none) W)
  have hl : ρ - ε ≤ mean (fun r => prob (C r)) := by
    unfold prob
    rw [mean_comm, ← mean_const (ι := Word (Option α) J) (ρ-ε)]
    exact mean_mono fun x => hpoint (V none x)
  have hu := average_missing hfix
  have hm : prob (fun rx : R × Word (Option α) J => M rx.1 rx.2) =
      mean (fun r => prob (M r)) := mean_prod (fun r x => indicator (M r x))
  rw [← hm] at hu
  have hh := line_probability_bound hρ hε.le (prob_nonneg _) hl hu
  suffices (fun rx : R × Word (Option α) J => M rx.1 rx.2) =
      (fun rx : R × Word (Option α) J =>
        ∀ a : α, expand (X rx.2) (fun k => some (L a k)) ∈ B rx.1) by rwa [this] at hh
  funext rx
  apply propext
  apply forall_congr'
  intro β
  change V (some β) (collapseWord (some β) rx.2) ∈ B rx.1 ↔ _
  rw [← hev, liftLine_apply]

set_option maxHeartbeats 1600000 in
/-- Average the conditional inequality; no correlation assertion is needed. -/
theorem random_line_bound {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε)
    (L : Line α I) :
    prob (fun rx : R × (I → Word (Option α) J) =>
      ∀ a : α, expand rx.2 (fun k => some (L a k)) ∈ B rx.1) ≤ 3 * ε / ρ := by
  classical
  obtain ⟨i,hi⟩ := L.proper
  rw [prob_split_blocks i (fun r X => ∀ a : α, expand X (fun k => some (L a k)) ∈ B r)]
  rw [← mean_const (ι := {j : I // j ≠ i} → Word (Option α) J) (3*ε/ρ)]
  apply mean_mono
  intro Y
  exact conditional_line_bound hρ hε hpart B hB hpoint hden L i hi Y

set_option maxHeartbeats 1600000 in
/-- Random substitution: construct a random subset of the smaller alphabet
with nearly uniform marginals and a small probability for each line. -/
theorem random_substitution {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε) :
    ∃ P : R × (I → Word (Option α) J) → Set (Word α I),
      (∀ w, ρ - ε ≤ prob (fun rx => w ∈ P rx)) ∧
      (∀ L : Line α I, prob (fun rx => ∀ x, L x ∈ P rx) ≤ 3 * ε / ρ) := by
  classical
  let P (rx : R × (I → Word (Option α) J)) : Set (Word α I) :=
    {w | expand rx.2 (fun k => some (w k)) ∈ B rx.1}
  refine ⟨P, ?_, ?_⟩
  · intro w
    unfold prob
    change ρ - ε ≤ mean (fun rx : R × (I → Word (Option α) J) =>
      indicator (expand rx.2 (fun k => some (w k)) ∈ B rx.1))
    rw [mean_prod (fun r X => indicator (expand X (fun k => some (w k)) ∈ B r)),mean_comm,
      ← mean_const (ι := I → Word (Option α) J) (ρ-ε)]
    apply mean_mono
    intro X
    exact hpoint (expand X (fun k => some (w k)))
  · intro L
    exact random_line_bound hρ hε hpart B hB hpoint hden L

set_option maxHeartbeats 1600000 in
/-- The probabilistic argument of Sections 4 and 5, with the three supplied
bounds (smaller alphabet, nearly uniform sections, and local density). -/
theorem random_block_contradiction {α I J R η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype R] [Nonempty R] [Fintype η]
    {ρ ε a : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (ha : 0 ≤ a)
    (hchoice : a + ε * (1 + 3 * Fintype.card (Line α I) / ρ) < ρ)
    (hsmall : ∀ S : Set (Word α I), LineFree S → density S ≤ a)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T ε ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β))
    (B : R → Set (Word (Option α) (I ⊕ (I × J))))
    (hB : ∀ r, LineFree (B r))
    (hpoint : ∀ w, ρ - ε ≤ prob (fun r => w ∈ B r))
    (hden : ∀ r (W : Subspace η (Option α) (I ⊕ (I × J))),
      density {u | W u ∈ B r} ≤ ρ + ε) : False := by
  classical
  obtain ⟨P, hP, hL⟩ := random_substitution hρ hε hpart B hB hpoint hden
  exact final_step P hρ hε.le ha hchoice hsmall hP hL

end DensityHalesJewett

/- Main.lean -/
namespace DensityHalesJewett
open Combinatorics
noncomputable local instance mainDecEq {X : Type*} : DecidableEq X := Classical.decEq X

set_option maxHeartbeats 1600000 in
theorem prob_fintype_irrel {X : Type*} (i j : Fintype X) (P : X → Prop) :
    @prob X i P = @prob X j P := by
  have h : i = j := Subsingleton.elim _ _
  subst j
  rfl

set_option maxHeartbeats 1600000 in
/-- All extremal infima are nonnegative. -/
theorem extremalInf_nonneg (α : Type*) [Fintype α] [Nonempty α] :
    0 ≤ extremalInf α := le_ciInf (fun _ => extremal_nonneg α _)

set_option maxHeartbeats 1600000 in
/-- The density of the inverse image of a line-free set under any variable
word is bounded by the extremal density of its parameter cube. -/
theorem subspace_local_extremal {α I η : Type*} [Fintype α] [Nonempty α]
    [Fintype η] (B : Set (Word α I)) (hB : LineFree B) (W : Subspace η α I) :
    density {u | W u ∈ B} ≤ extremal α η :=
  density_le_extremal (lineFree_pullback W hB)

set_option maxHeartbeats 1600000 in
/-- The family construction at fixed block and tile dimensions. -/
theorem substitution_family_at {α I J η : Type} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] [Fintype η]
    {δ : ℝ} (hρ : 0 < extremalInf (Option α)) (hδ : 0 < δ)
    (hcap : extremal (Option α) η ≤ extremalInf (Option α) + δ)
    (hpart : ∀ D : α → Set (Word (Option α) J),
      (∀ β, Insensitive β (D β)) →
      ∃ n : ℕ, ∃ T : Fin n → Subspace η (Option α) J,
        Partition T δ ∧ ∀ t β, (∀ u, T t u ∈ D β) ∨ (∀ u, T t u ∉ D β)) :
    ∃ (R : Type) (inst : Fintype R) (_ : Nonempty R),
      ∃ P : R → Set (Word α I),
        (∀ w, extremalInf (Option α) - δ ≤ @prob R inst (fun r => w ∈ P r)) ∧
        (∀ L : Line α I, @prob R inst (fun r => ∀ x, L x ∈ P r) ≤
          3 * δ / extremalInf (Option α)) := by
  classical
  obtain ⟨n,B,hB,hpoint⟩ := uniform_sections_exists (Option α) (I ⊕ (I × J)) hδ
  let R := Word (Option α) (Fin (n+1))
  have hden (r : R) (W : Subspace η (Option α) (I ⊕ (I × J))) :
      density {u | W u ∈ B r} ≤ extremalInf (Option α) + δ :=
    (subspace_local_extremal (B r) (hB r) W).trans hcap
  have hfamily : ∃ P : R × (I → Word (Option α) J) → Set (Word α I),
      (∀ w, extremalInf (Option α) - δ ≤ prob (fun rx => w ∈ P rx)) ∧
      (∀ L : Line α I, prob (fun rx => ∀ x, L x ∈ P rx) ≤
        3 * δ / extremalInf (Option α)) := by
    apply random_substitution (R := R) (η := η) hρ hδ hpart B hB
    · intro w
      refine (hpoint w).trans ?_
      exact (prob_fintype_irrel _ _ _).le
    · intro r W
      refine le_trans ?_ (hden r W)
      exact (density_fintype_irrel _ _ _).le
  obtain ⟨P,hP,hL⟩ := hfamily
  exact ⟨_,inferInstance,inferInstance,P,hP,hL⟩

set_option maxHeartbeats 1600000 in
/-- Lemma 4.3, with both errors at most ε. The inner estimate uses
δ = ρε/3; its numerical constants do not appear in the statement. -/
theorem substitution_family_exists {α I : Type} [Fintype α] [Nonempty α]
    [Fintype I] (hs : extremalInf α = 0) {ε : ℝ} (hε : 0 < ε)
    (hρ : 0 < extremalInf (Option α)) :
    ∃ (R : Type) (inst : Fintype R) (_ : Nonempty R),
      ∃ P : R → Set (Word α I),
        (∀ w, extremalInf (Option α) - ε ≤ @prob R inst (fun r => w ∈ P r)) ∧
        (∀ L : Line α I, @prob R inst (fun r => ∀ x, L x ∈ P r) ≤ ε) := by
  classical
  let ρ := extremalInf (Option α)
  let δ := ρ * ε / 3
  have hδ : 0 < δ := by dsimp [δ, ρ]; positivity
  have hρ1 : ρ ≤ 1 := (inf_le_extremal (Option α) 0).trans (extremal_le_one _ _)
  have hδle : δ ≤ ε := by
    dsimp [δ]
    linarith [mul_le_mul_of_nonneg_right hρ1 hε.le]
  have hδratio : 3 * δ / ρ = ε := by
    dsimp [δ]
    have hne : ρ ≠ 0 := ne_of_gt hρ
    field_simp [hne]
  obtain ⟨d,hd⟩ := exists_near_inf (Option α) hδ
  obtain ⟨b,hb⟩ := partition_all (smallSubspaces_of_inf_zero α hs) (d+1) hδ
  let J := Fin b
  have h := substitution_family_at (I := I) (J := J) (η := Fin (d+1)) hρ hδ
    hd.le (hb J (by simp [J]))
  obtain ⟨R,inst,hR,P,hP,hL⟩ := h
  refine ⟨R,inst,hR,P,?_,?_⟩
  · intro w
    exact (sub_le_sub_left hδle ρ).trans (hP w)
  · intro L
    exact (hL L).trans hδratio.le

set_option maxHeartbeats 1600000 in
/-- The direct extremal comparison: the larger-alphabet limiting density
is no greater than the smaller-alphabet extremal density in any dimension. -/
theorem extremalInf_option_le {α I : Type} [Fintype α] [Nonempty α]
    [Fintype I] (hs : extremalInf α = 0) :
    extremalInf (Option α) ≤ extremal α I := by
  classical
  by_cases hρ : 0 < extremalInf (Option α)
  · apply le_of_forall_pos_le_add
    intro ε hε
    let l : ℝ := (Fintype.card (Line α I) : ℝ) / Fintype.card (Word α I)
    have hl : 0 ≤ l := by dsimp [l]; positivity
    let δ := ε / (l + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨R,inst,hR,P,hP,hL⟩ := substitution_family_exists (I := I) hs hδ hρ
    let _ := inst
    let _ := hR
    have hlow : extremalInf (Option α) - δ ≤ mean (fun r => density (P r)) := by
      unfold density prob
      rw [mean_comm]
      simpa only [mean_const, prob] using mean_mono (fun w : Word α I => hP w)
    have hup := mean_density_le_sharp P
      (fun S hS => density_le_extremal hS) hL
    have hmul : δ * (l + 1) = ε := div_mul_cancel₀ _ (by linarith)
    change mean (fun r => density (P r)) ≤ extremal α I + l * δ at hup
    linarith
  · exact (le_of_not_gt hρ).trans (extremal_nonneg α I)

set_option maxHeartbeats 1600000 in
/-- Alphabet induction, taking the infimum of the direct comparison. -/
theorem extremalInf_option_zero {α : Type} [Fintype α] [Nonempty α]
    (hs : extremalInf α = 0) : extremalInf (Option α) = 0 := by
  apply le_antisymm _ (extremalInf_nonneg _)
  rw [← hs]
  exact le_ciInf (fun n => extremalInf_option_le (I := Fin (n+1)) hs)

set_option maxHeartbeats 1600000 in
/-- Alphabet permutations preserve the one-dimensional extremal density. -/
theorem extremal_alphabet_le {α β I : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype I] (e : α ≃ β) :
    extremal α I ≤ extremal β I := by
  let A := extremalSet α I
  let f : Word β I ≃ Word α I := (Equiv.refl I).arrowCongr e.symm
  let B : Set (Word β I) := {w | f w ∈ A}
  have hB : LineFree B := by
    intro L hL
    apply extremalSet_free α I (L.map e.symm)
    intro a
    have hh := hL (e a)
    change f (L (e a)) ∈ A at hh
    have hmap : L.map e.symm a = f (L (e a)) := by
      change L.map e.symm a = fun j => e.symm (L (e a) j)
      have h := L.map_apply e.symm (e a)
      simpa [Function.comp_def] using h
    rwa [hmap]
  have he : density B = density A :=
    mean_equiv f (fun w => indicator (w ∈ A))
  change density A ≤ extremal β I
  rw [← he]
  exact density_le_extremal hB

set_option maxHeartbeats 1600000 in
theorem extremal_alphabet_equiv {α β I : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype I] (e : α ≃ β) :
    extremal α I = extremal β I :=
  le_antisymm (extremal_alphabet_le e) (extremal_alphabet_le e.symm)

set_option maxHeartbeats 1600000 in
theorem extremalInf_alphabet_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    extremalInf α = extremalInf β := by
  unfold extremalInf
  congr 1
  funext n
  exact extremal_alphabet_equiv e

set_option maxHeartbeats 1600000 in
/-- A one-letter alphabet is the trivial base case. -/
theorem extremal_subsingleton_zero (α I : Type*) [Fintype α] [Nonempty α]
    [Subsingleton α] [Fintype I] [Nonempty I] : extremal α I = 0 := by
  let A := extremalSet α I
  have hA : A = ∅ := by
    ext w
    constructor
    · intro hw
      let L : Line α I := ⟨fun _ => none, ⟨Classical.arbitrary I,rfl⟩⟩
      exact (extremalSet_free α I L (fun a => by
        have h : L a = w := Subsingleton.elim _ _
        rwa [h])).elim
    · simp
  change density A = 0
  rw [hA]
  simp [density,prob,indicator]

set_option maxHeartbeats 1600000 in
theorem extremalInf_subsingleton_zero (α : Type*) [Fintype α] [Nonempty α]
    [Subsingleton α] : extremalInf α = 0 := by
  apply le_antisymm _ (extremalInf_nonneg α)
  have h := inf_le_extremal α 0
  rw [extremal_subsingleton_zero α (Fin (0+1))] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- The inductive proof for finite nonempty alphabets, not mathlib's HJ. -/
theorem extremalInf_fin_zero (n : ℕ) : extremalInf (Fin (n+1)) = 0 := by
  induction n with
  | zero => exact extremalInf_subsingleton_zero (Fin 1)
  | succ n ih =>
    let e : Option (Fin (n+1)) ≃ Fin (n+1+1) := Fintype.equivOfCardEq (by simp)
    rw [← extremalInf_alphabet_equiv e]
    exact extremalInf_option_zero ih

set_option maxHeartbeats 1600000 in
theorem extremalInf_zero (α : Type*) [Fintype α] [Nonempty α] : extremalInf α = 0 := by
  have hn : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨n,hn'⟩ : ∃ n : ℕ, Fintype.card α = n+1 := ⟨Fintype.card α - 1, by omega⟩
  let e : α ≃ Fin (n+1) := Fintype.equivOfCardEq (by simpa using hn')
  rw [extremalInf_alphabet_equiv e]
  exact extremalInf_fin_zero n


set_option maxHeartbeats 1600000 in
/-- Extremal density is monotone under increasing the coordinate cardinality. -/
theorem extremal_card_mono {α I J : Type*} [Fintype α] [Nonempty α]
    [Fintype I] [Fintype J] (h : Fintype.card I ≤ Fintype.card J) :
    extremal α J ≤ extremal α I := by
  let K := Fin (Fintype.card J - Fintype.card I)
  let e : I ⊕ K ≃ J := Fintype.equivOfCardEq (by simp [K]; omega)
  rw [← extremal_equiv (α := α) e]
  exact extremal_sum_le α I K

set_option maxHeartbeats 1600000 in
/-- The main theorem, with the word density expressed as a uniform probability.
The proof is the manuscript's self-contained alphabet induction. -/
theorem densityHalesJewett_of_fintype (α : Type*) [Fintype α] [Nonempty α]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {ι : Type*} [Fintype ι], N ≤ Fintype.card ι →
      ∀ A : Set (Word α ι), δ ≤ density A → ∃ L : Line α ι, ∀ a, L a ∈ A := by
  have hz := extremalInf_zero α
  obtain ⟨N,hN⟩ := exists_near_inf α hδ
  rw [hz,zero_add] at hN
  refine ⟨N+1,?_⟩
  intro ι _ hι A hA
  by_contra! h
  have hfree : LineFree A := by
    intro L hL
    obtain ⟨a,ha⟩ := h L
    exact ha (hL a)
  have he := extremal_card_mono (α := α) (I := Fin (N+1)) (J := ι) (by simpa using hι)
  have hh := density_le_extremal hfree
  have hden : density A ≤ extremal α ι := by
    refine le_trans ?_ hh
    exact (density_fintype_irrel _ _ A).le
  exact (not_lt_of_ge (hA.trans (hden.trans he))) hN

set_option maxHeartbeats 1600000 in
/-- The density Hales–Jewett theorem for words of length `n`. -/
theorem densityHalesJewett (α : Type*) [Fintype α] [Nonempty α]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Set (Word α (Fin n)),
      δ ≤ density A → ∃ L : Line α (Fin n), ∀ a, L a ∈ A := by
  obtain ⟨N, hN⟩ := densityHalesJewett_of_fintype α δ hδ
  refine ⟨N, ?_⟩
  intro n hn A hA
  apply hN (ι := Fin n) (by simpa using hn) A
  exact hA.trans (density_fintype_irrel _ _ _).le

end DensityHalesJewett


/-! ## 从组合直线到有限域上的加权平均

用 none 表示系数 0，some i 表示系数 a i。先对任意词权函数作阈值截断。
只要均值超过 2t，就能在权重至少为 t 的词中找到一条完整的直线。
由此得到关于均值的线性不等式，便于再对仿射映射取平均。
-/
namespace MO424284

open Combinatorics DensityHalesJewett
variable {k d : ℕ}

abbrev Letters (k : ℕ) := Option (Fin k)
abbrev Cube (k d : ℕ) := Fin d → Letters k
abbrev Lines (k d : ℕ) := Line (Letters k) (Fin d)

noncomputable def score (g : Cube k d → ℝ) (L : Lines k d) : ℝ :=
  g (L none) * ∏ i : Fin k, g (L (some i))

theorem cube_bound {t : ℝ} (ht : 0 < t)
    (hd : ∀ A : Set (Cube k d), t ≤ density A → ∃ L : Lines k d, ∀ a, L a ∈ A)
    (g : Cube k d → ℝ) (hg : ∀ w, 0 ≤ g w ∧ g w ≤ 1) :
    t ^ (k+1) * (mean g - 2*t) ≤ ∑ L : Lines k d, score g L := by
  classical
  have hnn (L : Lines k d) : 0 ≤ score g L :=
    mul_nonneg (hg _).1 (Finset.prod_nonneg fun _ _ => (hg _).1)
  by_cases h : mean g ≤ 2*t
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
      (Finset.sum_nonneg fun L _ => hnn L)
  let A : Set (Cube k d) := {w | t ≤ g w}
  have hav : mean g ≤ t + density A := by
    calc
      mean g ≤ mean (fun w => t + indicator (w ∈ A)) := by
        apply mean_mono
        intro w
        by_cases hw : w ∈ A
        · simp only [indicator, if_pos hw]
          linarith [(hg w).2]
        · simp only [indicator, if_neg hw, add_zero]
          exact le_of_not_ge hw
      _ = t + density A := by rw [mean_add, mean_const]; rfl
  obtain ⟨L, hL⟩ := hd A (by linarith)
  have hone : mean g ≤ 1 :=
    (mean_mono (g := fun _ => 1) fun w => (hg w).2).trans_eq (mean_const 1)
  calc
    _ ≤ t ^ (k+1) := mul_le_of_le_one_right (by positivity) (by linarith)
    _ = t * ∏ _i : Fin k, t := by simp [pow_succ, mul_comm]
    _ ≤ score g L := mul_le_mul (hL none)
      (Finset.prod_le_prod (fun _ _ => ht.le) (fun i _ => hL (some i)))
      (Finset.prod_nonneg fun _ _ => ht.le) (hg _).1
    _ ≤ _ := Finset.single_le_sum (f := score g) (fun M _ => hnn M) (Finset.mem_univ L)

variable {p : ℕ} [Fact (Nat.Prime p)]

def coeff (a : Fin k → ZMod p) : Letters k → ZMod p
  | none => 0
  | some i => a i

def weight (a : Fin k → ZMod p) (w : Cube k d) : ZMod p :=
  ∑ j, coeff a (w j)

/-- 一条直线上的权重是仿射函数。斜率是可变坐标的个数，介于 1 与 d 之间。 -/
theorem line_weight (a : Fin k → ZMod p) (L : Lines k d) (hp : d < p) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ x, weight a (L x) =
      weight a (L none) + coeff a x * c := by
  classical
  let S := Finset.univ.filter (fun j => L.idxFun j = none)
  have hs : 0 < S.card := by
    obtain ⟨j,hj⟩ := L.proper
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hlt : S.card < p := lt_of_le_of_lt (by simpa using Finset.card_le_univ S) hp
  refine ⟨S.card, ?_, ?_⟩
  · intro hz
    have hh := congrArg ZMod.val hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hh
    omega
  intro x
  have hc : coeff a x * (S.card : ZMod p) =
      ∑ j : Fin d, if L.idxFun j = none then coeff a x else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold weight
  rw [hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h : L.idxFun j <;> simp [h, coeff]

noncomputable def sample (a : Fin k → ZMod p) (f : ZMod p → ℝ)
    (z : ZMod p × ZMod p) (w : Cube k d) : ℝ :=
  f (z.2 + weight a w * z.1)

theorem sample_mean (a : Fin k → ZMod p) (f : ZMod p → ℝ) (w : Cube k d) :
    mean (fun z => sample a f z w) = mean f := by
  unfold sample
  rw [mean_prod (fun n m : ZMod p => f (m + weight a w * n))]
  have h (n : ZMod p) : mean (fun m => f (m + weight a w * n)) = mean f :=
    mean_equiv (Equiv.addRight (weight a w * n)) f
  simp_rw [h, mean_const]

noncomputable def pattern (a : Fin k → ZMod p) (f : ZMod p → ℝ)
    (n m : ZMod p) : ℝ :=
  f m * ∏ i : Fin k, f (m + a i * n)

/-- 固定组合直线后，先平移起点，再用非零斜率重排公差，恰好得到原平均。 -/
theorem score_mean (a : Fin k → ZMod p) (f : ZMod p → ℝ)
    (L : Lines k d) (hp : d < p) :
    mean (fun z => score (sample a f z) L) =
      mean (fun n => mean (pattern a f n)) := by
  obtain ⟨c,hc,hw⟩ := line_weight a L hp
  let b := weight a (L none)
  have he (n m : ZMod p) : score (sample a f (n,m)) L =
      pattern a f (c*n) (m + b*n) := by
    unfold score sample pattern
    dsimp only
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [hw (some i)]
    simp only [coeff, b, add_mul, mul_assoc, add_assoc]
  rw [mean_prod (fun n m : ZMod p => score (sample a f (n,m)) L)]
  have h (n : ZMod p) : mean (fun m => score (sample a f (n,m)) L) =
      mean (pattern a f (c*n)) := by
    simp_rw [he]
    exact mean_equiv (Equiv.addRight (b*n)) _
  simp_rw [h]
  exact mean_equiv (Equiv.mulLeft₀ c hc) (fun n => mean (pattern a f n))

theorem aggregate {t : ℝ} (ht : 0 < t)
    (hd : ∀ A : Set (Cube k d), t ≤ density A → ∃ L : Lines k d, ∀ a, L a ∈ A)
    (hp : d < p) (a : Fin k → ZMod p) (f : ZMod p → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    t ^ (k+1) * (mean f - 2*t) ≤ (Fintype.card (Lines k d) : ℝ) *
      mean (fun n => mean (pattern a f n)) := by
  have h := mean_mono (ι := ZMod p × ZMod p)
    (fun z => cube_bound ht hd (sample a f z) (fun _ => hf _))
  have hs : mean (fun z => mean (sample (d := d) a f z)) = mean f := by
    rw [mean_comm (sample (d := d) a f)]
    simp_rw [sample_mean, mean_const]
  rw [mean_mul, mean_sub, hs, mean_const, mean_sum] at h
  simpa only [fun L => score_mean a f L hp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] using h

theorem pattern_eq (a : Fin k → ZMod p) (f : ZMod p → ℝ) :
    mean (fun n => mean (pattern a f n)) =
      (∑ m : ZMod p, ∑ n : ZMod p,
        f m * ∏ i : Fin k, f (m + a i * n)) / (p : ℝ) ^ 2 := by
  rw [mean_comm (pattern a f)]
  simp only [mean, pattern, ZMod.card, ← Finset.sum_div, div_div,
    pow_two]

end MO424284

open MO424284 DensityHalesJewett

/-- 所有直线的总贡献至少为 (δ/4)^(k+1) · δ/2。
直线数只由字母表和维数决定，所以除以直线数即可得到一致正下界。 -/
theorem OMA.solution : type_of% @OMA.S_mo_424284_c2.main := by
  intro k δ hδ
  let t := δ / 4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨N, hN⟩ := densityHalesJewett (Letters k) t ht
  let d := N + 1
  have hd : ∀ A : Set (Cube k d), t ≤ density A → ∃ L : Lines k d, ∀ x, L x ∈ A :=
    hN d (Nat.le_succ N)
  haveI : Nonempty (Lines k d) := ⟨⟨fun _ => none, ⟨⟨0, Nat.succ_pos N⟩, rfl⟩⟩⟩
  have hpos : (0 : ℝ) < Fintype.card (Lines k d) := by exact_mod_cast Fintype.card_pos
  refine ⟨t ^ (k+1) * (δ / 2) / Fintype.card (Lines k d), by positivity, d+1, ?_⟩
  intro p hp hlarge a _ha _hne f hf hav
  have hm : δ ≤ mean f := by simpa only [mean, ZMod.card] using hav
  have h := aggregate ht hd hlarge a f hf
  rw [pattern_eq] at h
  apply (div_le_iff₀ hpos).mpr
  rw [mul_comm _ (Fintype.card (Lines k d) : ℝ)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (show δ / 2 ≤ mean f - 2*t by dsimp [t]; linarith) (by positivity)) h
