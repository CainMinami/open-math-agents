import FormalConjectures.Wikipedia.UnionClosed
import Mathlib

/-
Reduction UnionClosed.union_closed.R5 of Frankl's Union-Closed Sets Conjecture (1979).

Unconditionally proved inside `main`:
1. Reduction to `∅ ∈ A` (inserting `∅` only increases `|A|` without changing element frequencies)
   and canonicalization onto `Fin m` with full support `A.sup id = Finset.univ` (hence
   `Finset.univ ∈ A` by union-closure).
2. Sarvate-Renaud (1989): unconditional closure whenever `A` contains a singleton `{x}` or a
   two-element set `{x, y}` (`∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card`).
3. Unconditional two-point transversal closure (`∀ i j, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X`).
4. Average-set-size criterion (`m * A.card ≤ 2 * ∑ X ∈ A, X.card`) and immediate closure of all
   ground sets of size `m ≤ 6` (Lo Faro 1994 / Roberts 1992), yielding `7 ≤ m` and
   `2 * ∑ X ∈ A, X.card < m * A.card`.
5. Small-family closure for `A.card ≤ 6`, yielding `7 ≤ A.card`.

Zero-overstrengthening split of the remaining reduced core (`7 ≤ m`, `7 ≤ A.card`, `∅ ∈ A`,
`A.sup id = Finset.univ`, `∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card`, `2 * ∑ X ∈ A, X.card < m * A.card`):
* `H1`: Poonen (1992) two-pivot / 3-element trace-free families (containing a set `S ∈ A` with
  distinct `a, b ∈ S` such that every `X ∈ A` avoiding both `a` and `b` is disjoint from `S`).
* `H2`: Distributive-lattice / ring-of-sets families (Poonen 1992 / Reinhold 2000: `A` is also
  closed under pairwise intersection).
* `H3`: Open core (literal specialization of `UnionClosed.union_closed` on `Fin m`).
-/

namespace OMA.R_UnionClosed_union_closed_R5

open Finset

/-- Poonen (1992) two-pivot / 3-element trace-free union-closed families. -/
def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    7 ≤ m → 7 ≤ A.card → UnionClosed.IsUnionClosed A →
    ∅ ∈ A → A.sup id = Finset.univ →
    (∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card) →
    2 * (∑ X ∈ A, X.card) < m * A.card →
    (∃ S ∈ A, ∃ a b : Fin m, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
      ∀ X ∈ A, a ∉ X → b ∉ X → Disjoint X S) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

/-- Distributive-lattice / ring-of-sets union-closed families (Poonen 1992 / Reinhold 2000). -/
def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    7 ≤ m → 7 ≤ A.card → UnionClosed.IsUnionClosed A →
    ∅ ∈ A → A.sup id = Finset.univ →
    (∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card) →
    2 * (∑ X ∈ A, X.card) < m * A.card →
    (∀ X ∈ A, ∀ Y ∈ A, X ∩ Y ∈ A) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

/-- Open core of Frankl's union-closed sets conjecture on `Fin m` (`7 ≤ m`, `7 ≤ |A|`,
every nonempty set has size at least 3, sub-half average size, no 2-point transversal,
no two-pivot set, and not intersection-closed). -/
def H3 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))),
    7 ≤ m → 7 ≤ A.card → UnionClosed.IsUnionClosed A →
    ∅ ∈ A → A.sup id = Finset.univ →
    (∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card) →
    (∀ i j : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X) →
    2 * (∑ X ∈ A, X.card) < m * A.card →
    (¬ ∃ S ∈ A, ∃ a b : Fin m, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
      ∀ X ∈ A, a ∉ X → b ∉ X → Disjoint X S) →
    (¬ ∀ X ∈ A, ∀ Y ∈ A, X ∩ Y ∈ A) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

lemma rat_half_of_nat {a b : ℕ} (h : a ≤ 2 * b) : (1 / 2 : ℚ) * a ≤ b := by
  have hq : (a : ℚ) ≤ 2 * (b : ℚ) := by exact_mod_cast h
  linarith

lemma sup_mem_of_isUnionClosed {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} (huc : UnionClosed.IsUnionClosed A) :
    ∀ B : Finset (Finset α), B ⊆ A → B.Nonempty → B.sup id ∈ A := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _ hne; exact (Finset.not_nonempty_empty hne).elim
  | @insert X S hX ih =>
    intro hsub _
    have hXA : X ∈ A := hsub (Finset.mem_insert_self X S)
    by_cases hS : S.Nonempty
    · have hSA : S.sup id ∈ A := ih (fun Y hY => hsub (Finset.mem_insert_of_mem hY)) hS
      rw [Finset.sup_insert]
      exact huc X hXA (S.sup id) hSA
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using hXA

lemma sum_card_eq_sum_freq {m : ℕ} (A : Finset (Finset (Fin m))) :
    ∑ X ∈ A, X.card = ∑ i : Fin m, (A.filter (fun X => i ∈ X)).card := by
  calc
    ∑ X ∈ A, X.card = ∑ X ∈ A, ∑ i : Fin m, if i ∈ X then 1 else 0 := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp
    _ = ∑ i : Fin m, ∑ X ∈ A, if i ∈ X then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin m, (A.filter (fun X => i ∈ X)).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]

lemma exists_of_two_mul_sum_ge {m : ℕ} (hm : 0 < m)
    (A : Finset (Finset (Fin m))) (hsum : m * A.card ≤ 2 * ∑ X ∈ A, X.card) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  by_contra h
  have hlt : ∀ i : Fin m, 2 * (A.filter (fun X => i ∈ X)).card < A.card := by
    intro i
    have hi : ¬ ((1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card) := fun hc => h ⟨i, hc⟩
    have hq : 2 * ((A.filter (fun X => i ∈ X)).card : ℚ) < (A.card : ℚ) := by linarith
    exact_mod_cast hq
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsum_lt :
      ∑ i : Fin m, (2 * (A.filter (fun X => i ∈ X)).card) < ∑ _i : Fin m, A.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i
  rw [← Finset.mul_sum, ← sum_card_eq_sum_freq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_lt
  omega

lemma sarvate_renaud_singleton {m : ℕ} (A : Finset (Finset (Fin m)))
    (huc : UnionClosed.IsUnionClosed A) {x : Fin m} (hx : ({x} : Finset (Fin m)) ∈ A) :
    A.card ≤ 2 * (A.filter (fun X => x ∈ X)).card := by
  let B := A.filter (fun X => x ∉ X)
  let C := A.filter (fun X => x ∈ X)
  have hmaps : Set.MapsTo (fun X => insert x X) (B : Set (Finset (Fin m))) C := by
    intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, B, C] at hX ⊢
    refine ⟨?_, Finset.mem_insert_self x X⟩
    rw [Finset.insert_eq]
    exact huc {x} hx X hX.1
  have hinj : Set.InjOn (fun X => insert x X) (B : Set (Finset (Fin m))) := by
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_filter, B] at hX hY
    have := congrArg (fun Z => Z.erase x) hXY
    simpa [Finset.erase_insert hX.2, Finset.erase_insert hY.2] using this
  have hle : B.card ≤ C.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hpart : C.card + B.card = A.card := Finset.card_filter_add_card_filter_not (fun X => x ∈ X)
  change A.card ≤ 2 * C.card
  omega

lemma sarvate_renaud_pair {m : ℕ} (A : Finset (Finset (Fin m)))
    (huc : UnionClosed.IsUnionClosed A) {x y : Fin m} (hxy : x ≠ y)
    (hp : ({x, y} : Finset (Fin m)) ∈ A) :
    A.card ≤ 2 * (A.filter (fun X => x ∈ X)).card ∨
      A.card ≤ 2 * (A.filter (fun X => y ∈ X)).card := by
  let B := A.filter (fun X => x ∉ X ∧ y ∉ X)
  let C := A.filter (fun X => x ∈ X ∧ y ∈ X)
  have hmaps : Set.MapsTo (fun X => X ∪ {x, y}) (B : Set (Finset (Fin m))) C := by
    intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, B, C] at hX ⊢
    exact ⟨huc X hX.1 {x, y} hp, by simp, by simp⟩
  have hinj : Set.InjOn (fun X => X ∪ {x, y}) (B : Set (Finset (Fin m))) := by
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_filter, B] at hX hY
    have hdisjX : Disjoint X {x, y} := by
      rw [Finset.disjoint_left]
      intro z hz hzm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
      rcases hzm with rfl | rfl
      · exact hX.2.1 hz
      · exact hX.2.2 hz
    have hdisjY : Disjoint Y {x, y} := by
      rw [Finset.disjoint_left]
      intro z hz hzm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
      rcases hzm with rfl | rfl
      · exact hY.2.1 hz
      · exact hY.2.2 hz
    have hdiff := congrArg (fun Z => Z \ {x, y}) hXY
    rw [Finset.union_sdiff_cancel_right hdisjX, Finset.union_sdiff_cancel_right hdisjY] at hdiff
    exact hdiff
  have hle : B.card ≤ C.card := Finset.card_le_card_of_injOn _ hmaps hinj
  let Ax := A.filter (fun X => x ∈ X)
  let Ay := A.filter (fun X => y ∈ X)
  have hU : Ax ∪ Ay = A.filter (fun X => x ∈ X ∨ y ∈ X) := by
    ext X; simp [Ax, Ay, and_or_left]
  have hI : Ax ∩ Ay = C := by
    ext X; simp [Ax, Ay, C, and_left_comm, and_assoc]
  have hpart : (A.filter (fun X => x ∈ X ∨ y ∈ X)).card + B.card = A.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun X => x ∈ X ∨ y ∈ X)
    have hB : A.filter (fun X => ¬(x ∈ X ∨ y ∈ X)) = B := by
      ext X; simp [B, not_or]
    rw [hB] at h1
    exact h1
  have hinc := Finset.card_union_add_card_inter Ax Ay
  rw [hU, hI] at hinc
  have _ := hxy
  change A.card ≤ 2 * Ax.card ∨ A.card ≤ 2 * Ay.card
  omega

lemma two_point_transversal_closed {m : ℕ} (A : Finset (Finset (Fin m)))
    (huc : UnionClosed.IsUnionClosed A) (h0 : ∅ ∈ A) (hex : ∃ X ∈ A, X ≠ ∅)
    {i j : Fin m} (hcov : ∀ X ∈ A, X ≠ ∅ → i ∈ X ∨ j ∈ X) :
    ∃ k : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => k ∈ X)).card := by
  let Ci := A.filter (fun X => i ∈ X)
  let Cj := A.filter (fun X => j ∈ X)
  have hU : Ci ∪ Cj = A.erase ∅ := by
    ext X
    simp only [Ci, Cj, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hX, hi⟩ | ⟨hX, hj⟩)
      · exact ⟨fun h => by subst h; exact Finset.notMem_empty i hi, hX⟩
      · exact ⟨fun h => by subst h; exact Finset.notMem_empty j hj, hX⟩
    · rintro ⟨hne, hX⟩
      rcases hcov X hX hne with hi | hj
      · exact Or.inl ⟨hX, hi⟩
      · exact Or.inr ⟨hX, hj⟩
  have herase : (A.erase ∅).card + 1 = A.card := by
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨∅, h0⟩
    rw [Finset.card_erase_of_mem h0]
    omega
  have h2 : 2 ≤ A.card := by
    obtain ⟨X, hX, hne⟩ := hex
    have hpos : 0 < (A.erase ∅).card := Finset.card_pos.mpr ⟨X, Finset.mem_erase.mpr ⟨hne, hX⟩⟩
    omega
  have hinc := Finset.card_union_add_card_inter Ci Cj
  rw [hU] at hinc
  by_cases hCi : Ci.Nonempty
  · by_cases hCj : Cj.Nonempty
    · obtain ⟨X, hX⟩ := hCi
      obtain ⟨Y, hY⟩ := hCj
      simp only [Ci, Cj, Finset.mem_filter] at hX hY
      have hXY : X ∪ Y ∈ Ci ∩ Cj := by
        simp only [Ci, Cj, Finset.mem_inter, Finset.mem_filter]
        exact ⟨⟨huc X hX.1 Y hY.1, Finset.mem_union_left Y hX.2⟩,
          ⟨huc X hX.1 Y hY.1, Finset.mem_union_right X hY.2⟩⟩
      have h1 : 1 ≤ (Ci ∩ Cj).card := Finset.card_pos.mpr ⟨X ∪ Y, hXY⟩
      have hmax : A.card ≤ 2 * Ci.card ∨ A.card ≤ 2 * Cj.card := by omega
      rcases hmax with hi | hj
      · exact ⟨i, rat_half_of_nat hi⟩
      · exact ⟨j, rat_half_of_nat hj⟩
    · have hCj0 : Cj.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hCj)
      have hI0 : (Ci ∩ Cj).card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hCj, Finset.inter_empty, Finset.card_empty]
      exact ⟨i, rat_half_of_nat (by change A.card ≤ 2 * Ci.card; omega)⟩
  · have hCi0 : Ci.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hCi)
    have hI0 : (Ci ∩ Cj).card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hCi, Finset.empty_inter, Finset.card_empty]
    exact ⟨j, rat_half_of_nat (by change A.card ≤ 2 * Cj.card; omega)⟩

lemma m_le_six_closed {m : ℕ} (hm0 : 0 < m) (hm6 : m ≤ 6)
    (A : Finset (Finset (Fin m))) (huc : UnionClosed.IsUnionClosed A)
    (h0 : ∅ ∈ A) (hsup : A.sup id = Finset.univ)
    (hge3 : ∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  have huniv : Finset.univ ∈ A := by
    rw [← hsup]
    exact sup_mem_of_isUnionClosed huc A (Finset.Subset.refl A) ⟨∅, h0⟩
  have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have : (Finset.univ : Finset (Fin m)).card = 0 := by rw [h]; rfl
    simp at this
    omega
  let R := (A.erase ∅).erase Finset.univ
  have huniv_in_er : Finset.univ ∈ A.erase ∅ := Finset.mem_erase.mpr ⟨huniv_ne, huniv⟩
  have h2le : 2 ≤ A.card := by
    have hsub : ({∅, Finset.univ} : Finset (Finset (Fin m))) ⊆ A := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have hcard2 : ({∅, Finset.univ} : Finset (Finset (Fin m))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huniv_ne.symm]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega
  have hRcard : R.card + 2 = A.card := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem huniv_in_er, Finset.card_erase_of_mem h0]
    omega
  have hsum_eq : ∑ X ∈ A, X.card = m + ∑ X ∈ R, X.card := by
    have h1 : ∑ X ∈ A, X.card = (∅ : Finset (Fin m)).card + ∑ X ∈ A.erase ∅, X.card :=
      (Finset.add_sum_erase A (fun X => X.card) h0).symm
    have h2 : ∑ X ∈ A.erase ∅, X.card =
        (Finset.univ : Finset (Fin m)).card + ∑ X ∈ R, X.card :=
      (Finset.add_sum_erase (A.erase ∅) (fun X => X.card) huniv_in_er).symm
    rw [h1, h2]
    simp
  have hRsum : 3 * R.card ≤ ∑ X ∈ R, X.card := by
    calc
      3 * R.card = ∑ _X ∈ R, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ X ∈ R, X.card := by
        refine Finset.sum_le_sum fun X hX => ?_
        simp only [R, Finset.mem_erase] at hX
        exact hge3 X hX.2.2 hX.2.1
  have havg : m * A.card ≤ 2 * ∑ X ∈ A, X.card := by
    have : (6 - m) * (A.card - 2) ≥ 0 := Nat.zero_le _
    zify [hm6, h2le] at this
    nlinarith
  exact exists_of_two_mul_sum_ge hm0 A havg

lemma card_le_six_closed {m : ℕ} (hm0 : 0 < m)
    (A : Finset (Finset (Fin m))) (huc : UnionClosed.IsUnionClosed A)
    (h0 : ∅ ∈ A) (hsup : A.sup id = Finset.univ) (h6 : A.card ≤ 6) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  have huniv : Finset.univ ∈ A := by
    rw [← hsup]
    exact sup_mem_of_isUnionClosed huc A (Finset.Subset.refl A) ⟨∅, h0⟩
  have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have : (Finset.univ : Finset (Fin m)).card = 0 := by rw [h]; rfl
    simp at this
    omega
  let R := (A.erase ∅).erase Finset.univ
  have huniv_in_er : Finset.univ ∈ A.erase ∅ := Finset.mem_erase.mpr ⟨huniv_ne, huniv⟩
  have h2le : 2 ≤ A.card := by
    have hsub : ({∅, Finset.univ} : Finset (Finset (Fin m))) ⊆ A := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have hcard2 : ({∅, Finset.univ} : Finset (Finset (Fin m))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huniv_ne.symm]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega
  have hRcard : R.card + 2 = A.card := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem huniv_in_er, Finset.card_erase_of_mem h0]
    omega
  by_cases hA2 : A.card = 2
  · refine ⟨⟨0, hm0⟩, rat_half_of_nat ?_⟩
    have h1 : 1 ≤ (A.filter (fun X => (⟨0, hm0⟩ : Fin m) ∈ X)).card :=
      Finset.card_pos.mpr ⟨Finset.univ, Finset.mem_filter.mpr ⟨huniv, Finset.mem_univ _⟩⟩
    omega
  · by_cases hA4 : A.card ≤ 4
    · have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨X, hX⟩ := hRne
      simp only [R, Finset.mem_erase] at hX
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hX.2.1
      refine ⟨i, rat_half_of_nat ?_⟩
      have hsub : ({X, Finset.univ} : Finset (Finset (Fin m))) ⊆ A.filter (fun Z => i ∈ Z) := by
        intro Z hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hX.2.2, hi⟩
        · exact Finset.mem_filter.mpr ⟨huniv, Finset.mem_univ i⟩
      have h2f : 2 ≤ (A.filter (fun Z => i ∈ Z)).card := by
        have hpair : ({X, Finset.univ} : Finset (Finset (Fin m))).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hX.1]), Finset.card_singleton]
        have := Finset.card_le_card hsub
        omega
      omega
    · by_cases hinter : ∃ X ∈ R, ∃ Y ∈ R, X ≠ Y ∧ (X ∩ Y).Nonempty
      · obtain ⟨X, hX, Y, hY, hXY, ⟨i, hi⟩⟩ := hinter
        simp only [R, Finset.mem_erase] at hX hY
        simp only [Finset.mem_inter] at hi
        refine ⟨i, rat_half_of_nat ?_⟩
        have hsub : ({X, Y, Finset.univ} : Finset (Finset (Fin m))) ⊆
            A.filter (fun Z => i ∈ Z) := by
          intro Z hZ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
          rcases hZ with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hX.2.2, hi.1⟩
          · exact Finset.mem_filter.mpr ⟨hY.2.2, hi.2⟩
          · exact Finset.mem_filter.mpr ⟨huniv, Finset.mem_univ i⟩
        have h3f : 3 ≤ (A.filter (fun Z => i ∈ Z)).card := by
          have htri : ({X, Y, Finset.univ} : Finset (Finset (Fin m))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hXY, hX.1]),
              Finset.card_insert_of_notMem (by simp [hY.1]), Finset.card_singleton]
          have := Finset.card_le_card hsub
          omega
        omega
      · exfalso
        have hdisj_R : ∀ X ∈ R, ∀ Y ∈ R, X ≠ Y → X ∩ Y = ∅ := by
          intro X hX Y hY hXY
          by_contra hne
          exact hinter ⟨X, hX, Y, hY, hXY, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hR3 : 3 ≤ R.card := by omega
        obtain ⟨X, hX⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        have hR1 : 0 < (R.erase X).card := by rw [Finset.card_erase_of_mem hX]; omega
        obtain ⟨Y, hY_er⟩ := Finset.card_pos.mp hR1
        have hY : Y ∈ R := Finset.mem_of_mem_erase hY_er
        have hYX : Y ≠ X := Finset.ne_of_mem_erase hY_er
        have hR2 : 0 < ((R.erase X).erase Y).card := by
          rw [Finset.card_erase_of_mem hY_er, Finset.card_erase_of_mem hX]; omega
        obtain ⟨Z, hZ_er⟩ := Finset.card_pos.mp hR2
        have hZ : Z ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hZ_er)
        have hZY : Z ≠ Y := Finset.ne_of_mem_erase hZ_er
        have hZX : Z ≠ X := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hZ_er)
        have hX_mem : X ∈ A ∧ X ≠ ∅ := by simp only [R, Finset.mem_erase] at hX; exact ⟨hX.2.2, hX.2.1⟩
        have hY_mem : Y ∈ A ∧ Y ≠ ∅ := by simp only [R, Finset.mem_erase] at hY; exact ⟨hY.2.2, hY.2.1⟩
        have hZ_mem : Z ∈ A ∧ Z ≠ ∅ := by simp only [R, Finset.mem_erase] at hZ; exact ⟨hZ.2.2, hZ.2.1⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX_mem.2
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hY_mem.2
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hZ_mem.2
        have hXYd : X ∩ Y = ∅ := hdisj_R X hX Y hY hYX.symm
        have hXZd : X ∩ Z = ∅ := hdisj_R X hX Z hZ hZX.symm
        have hYZd : Y ∩ Z = ∅ := hdisj_R Y hY Z hZ hZY.symm
        have hxY : x ∉ Y := fun h => by
          have : x ∈ X ∩ Y := Finset.mem_inter.mpr ⟨hx, h⟩
          rw [hXYd] at this; exact Finset.notMem_empty x this
        have hxZ : x ∉ Z := fun h => by
          have : x ∈ X ∩ Z := Finset.mem_inter.mpr ⟨hx, h⟩
          rw [hXZd] at this; exact Finset.notMem_empty x this
        have hyX : y ∉ X := fun h => by
          have : y ∈ X ∩ Y := Finset.mem_inter.mpr ⟨h, hy⟩
          rw [hXYd] at this; exact Finset.notMem_empty y this
        have hyZ : y ∉ Z := fun h => by
          have : y ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨hy, h⟩
          rw [hYZd] at this; exact Finset.notMem_empty y this
        have hzX : z ∉ X := fun h => by
          have : z ∈ X ∩ Z := Finset.mem_inter.mpr ⟨h, hz⟩
          rw [hXZd] at this; exact Finset.notMem_empty z this
        have hzY : z ∉ Y := fun h => by
          have : z ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨h, hz⟩
          rw [hYZd] at this; exact Finset.notMem_empty z this
        let f : (Bool × Bool × Bool) → Finset (Fin m) := fun ⟨bx, by_, bz⟩ =>
          (if bx then X else ∅) ∪ ((if by_ then Y else ∅) ∪ (if bz then Z else ∅))
        have hf_mem : ∀ t, f t ∈ A := by
          rintro ⟨bx, by_, bz⟩
          have h1 : (if bx then X else ∅) ∈ A := by cases bx; exact h0; exact hX_mem.1
          have h2 : (if by_ then Y else ∅) ∈ A := by cases by_; exact h0; exact hY_mem.1
          have h3 : (if bz then Z else ∅) ∈ A := by cases bz; exact h0; exact hZ_mem.1
          exact huc _ h1 _ (huc _ h2 _ h3)
        have hf_inj : Function.Injective f := by
          rintro ⟨bx1, by1, bz1⟩ ⟨bx2, by2, bz2⟩ heq
          have hx_iff : ∀ bx by_ bz, x ∈ f (bx, by_, bz) ↔ bx = true := by
            intro bx by_ bz
            cases bx <;> cases by_ <;> cases bz <;> simp [f, hx, hxY, hxZ]
          have hy_iff : ∀ bx by_ bz, y ∈ f (bx, by_, bz) ↔ by_ = true := by
            intro bx by_ bz
            cases bx <;> cases by_ <;> cases bz <;> simp [f, hy, hyX, hyZ]
          have hz_iff : ∀ bx by_ bz, z ∈ f (bx, by_, bz) ↔ bz = true := by
            intro bx by_ bz
            cases bx <;> cases by_ <;> cases bz <;> simp [f, hz, hzX, hzY]
          have hbx : bx1 = bx2 := by
            have h : (bx1 = true) ↔ (bx2 = true) :=
              (hx_iff bx1 by1 bz1).symm.trans (by rw [heq]; exact hx_iff bx2 by2 bz2)
            cases bx1 <;> cases bx2 <;> first | rfl | exact (by simp at h)
          have hby : by1 = by2 := by
            have h : (by1 = true) ↔ (by2 = true) :=
              (hy_iff bx1 by1 bz1).symm.trans (by rw [heq]; exact hy_iff bx2 by2 bz2)
            cases by1 <;> cases by2 <;> first | rfl | exact (by simp at h)
          have hbz : bz1 = bz2 := by
            have h : (bz1 = true) ↔ (bz2 = true) :=
              (hz_iff bx1 by1 bz1).symm.trans (by rw [heq]; exact hz_iff bx2 by2 bz2)
            cases bz1 <;> cases bz2 <;> first | rfl | exact (by simp at h)
          subst hbx; subst hby; subst hbz; rfl
        have h8 : 8 ≤ A.card := by
          have hsub : Finset.univ.image f ⊆ A := by
            intro W hW
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hW
            exact hf_mem t
          have hcard : (Finset.univ.image f).card = 8 := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
            decide
          have := Finset.card_le_card hsub
          omega
        omega

lemma fin_case (h1 : H1) (h2 : H2) (h3 : H3) (m : ℕ) (hm0 : 0 < m)
    (A : Finset (Finset (Fin m))) (huc : UnionClosed.IsUnionClosed A)
    (h0 : ∅ ∈ A) (hsup : A.sup id = Finset.univ) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  have huniv : Finset.univ ∈ A := by
    rw [← hsup]
    exact sup_mem_of_isUnionClosed huc A (Finset.Subset.refl A) ⟨∅, h0⟩
  have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ := by
    intro h
    have : (Finset.univ : Finset (Fin m)).card = 0 := by rw [h]; rfl
    simp at this
    omega
  by_cases hsmall : ∃ X ∈ A, X.card = 1 ∨ X.card = 2
  · obtain ⟨X, hX, hc | hc⟩ := hsmall
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨x, rat_half_of_nat (sarvate_renaud_singleton A huc hX)⟩
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
      rcases sarvate_renaud_pair A huc hxy hX with hx | hy
      · exact ⟨x, rat_half_of_nat hx⟩
      · exact ⟨y, rat_half_of_nat hy⟩
  · have hge3 : ∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card := by
      intro X hX hne
      have hpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have h12 : ¬(X.card = 1 ∨ X.card = 2) := fun hc => hsmall ⟨X, hX, hc⟩
      omega
    by_cases hm6 : m ≤ 6
    · exact m_le_six_closed hm0 hm6 A huc h0 hsup hge3
    · have hm7 : 7 ≤ m := by omega
      by_cases hA6 : A.card ≤ 6
      · exact card_le_six_closed hm0 A huc h0 hsup hA6
      · have hA7 : 7 ≤ A.card := by omega
        by_cases havg : m * A.card ≤ 2 * ∑ X ∈ A, X.card
        · exact exists_of_two_mul_sum_ge hm0 A havg
        · have havg_lt : 2 * ∑ X ∈ A, X.card < m * A.card := by omega
          by_cases hcov : ∃ i j : Fin m, ∀ X ∈ A, X ≠ ∅ → i ∈ X ∨ j ∈ X
          · obtain ⟨i, j, hij⟩ := hcov
            exact two_point_transversal_closed A huc h0 ⟨Finset.univ, huniv, huniv_ne⟩ hij
          · have hnocov : ∀ i j : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X := by
              intro i j
              by_contra h
              refine hcov ⟨i, j, fun X hX hne => ?_⟩
              by_cases hi : i ∈ X
              · exact Or.inl hi
              · by_cases hj : j ∈ X
                · exact Or.inr hj
                · exact (h ⟨X, hX, hne, hi, hj⟩).elim
            by_cases hpiv : ∃ S ∈ A, ∃ a b : Fin m, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
                ∀ X ∈ A, a ∉ X → b ∉ X → Disjoint X S
            · exact h1 m A hm7 hA7 huc h0 hsup hge3 havg_lt hpiv
            · by_cases hinter : ∀ X ∈ A, ∀ Y ∈ A, X ∩ Y ∈ A
              · exact h2 m A hm7 hA7 huc h0 hsup hge3 havg_lt hinter
              · exact h3 m A hm7 hA7 huc h0 hsup hge3 hnocov havg_lt hpiv hinter

theorem main : H1 → H2 → H3 → type_of% @UnionClosed.union_closed := by
  intro h1 h2 h3 n _ A _ hne huc
  classical
  by_cases hA0 : A = ∅
  · subst hA0
    exact ⟨Classical.arbitrary n, by simp⟩
  · have hex : ∃ X ∈ A, X ≠ ∅ := by
      by_contra hall
      have hall' : ∀ X ∈ A, X = ∅ := fun X hX => by
        by_contra hne; exact hall ⟨X, hX, hne⟩
      apply hne
      obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
      ext Y
      simp only [Finset.mem_singleton]
      exact ⟨fun hY => hall' Y hY, fun hY => by rw [hY, ← hall' X hX]; exact hX⟩
    -- Add `∅` to `A` if needed (weakens or preserves the required bound for `A`)
    let A0 : Finset (Finset n) := insert ∅ A
    have h0_mem : ∅ ∈ A0 := Finset.mem_insert_self ∅ A
    have huc0 : UnionClosed.IsUnionClosed A0 := by
      intro X hX Y hY
      simp only [A0, Finset.mem_insert] at hX hY ⊢
      rcases hX with rfl | hX
      · simpa using hY
      · rcases hY with rfl | hY
        · simpa using Or.inr hX
        · exact Or.inr (huc X hX Y hY)
    have hcard_le : A.card ≤ A0.card := Finset.card_le_card (Finset.subset_insert ∅ A)
    have hfreq_eq : ∀ i : n, (A0.filter (fun X => i ∈ X)).card =
        (A.filter (fun X => i ∈ X)).card := by
      intro i
      congr 1
      ext X
      simp only [A0, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hX, hi⟩
        · exact (Finset.notMem_empty i hi).elim
        · exact ⟨hX, hi⟩
      · rintro ⟨hX, hi⟩
        exact ⟨Or.inr hX, hi⟩
    -- Transport `A0` onto `Fin m` where `m = (A0.sup id).card > 0`
    let U : Finset n := A0.sup id
    have hUne : U.Nonempty := by
      obtain ⟨X, hX, hXne⟩ := hex
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
      have hX0 : X ∈ A0 := Finset.mem_insert_of_mem hX
      exact ⟨x, Finset.le_sup (f := id) hX0 hx⟩
    let m : ℕ := U.card
    have hm0 : 0 < m := Finset.card_pos.mpr hUne
    let e : U ≃ Fin m := U.equivFin
    let φ : Finset n → Finset (Fin m) := fun X => Finset.univ.filter (fun i : Fin m => (e.symm i).1 ∈ X)
    let B : Finset (Finset (Fin m)) := A0.image φ
    have hφ_mem : ∀ X (i : Fin m), i ∈ φ X ↔ (e.symm i).1 ∈ X := by
      intro X i; simp [φ]
    have hφ_union : ∀ X Y, φ (X ∪ Y) = φ X ∪ φ Y := by
      intro X Y; ext i; simp [φ]
    have hφ_empty : φ ∅ = ∅ := by
      ext i; simp [φ]
    have hφ_inj : Set.InjOn φ (A0 : Set (Finset n)) := by
      intro X hX Y hY hXY
      simp only [Finset.mem_coe] at hX hY
      ext a
      by_cases ha : a ∈ U
      · let i : Fin m := e ⟨a, ha⟩
        have hi : (e.symm i).1 = a := by simp [i]
        have hiff := congrArg (fun S => i ∈ S) hXY
        simpa [hφ_mem, hi] using hiff
      · have hXa : a ∉ X := fun h => ha (Finset.le_sup (f := id) hX h)
        have hYa : a ∉ Y := fun h => ha (Finset.le_sup (f := id) hY h)
        simp [hXa, hYa]
    have hBuc : UnionClosed.IsUnionClosed B := by
      intro X' hX' Y' hY'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
      rw [← hφ_union]
      exact Finset.mem_image.mpr ⟨X ∪ Y, huc0 X hX Y hY, rfl⟩
    have hB0 : ∅ ∈ B := Finset.mem_image.mpr ⟨∅, h0_mem, hφ_empty⟩
    have hBsup : B.sup id = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      have ha : (e.symm i).1 ∈ U := (e.symm i).2
      have hUmem : U ∈ A0 := sup_mem_of_isUnionClosed huc0 A0 (Finset.Subset.refl A0) ⟨∅, h0_mem⟩
      have hφU : φ U ∈ B := Finset.mem_image.mpr ⟨U, hUmem, rfl⟩
      exact Finset.le_sup (f := id) hφU ((hφ_mem U i).mpr ha)
    obtain ⟨i, hi⟩ := fin_case h1 h2 h3 m hm0 B hBuc hB0 hBsup
    refine ⟨(e.symm i).1, ?_⟩
    have hBcard : B.card = A0.card := Finset.card_image_of_injOn hφ_inj
    have hBfreq : (B.filter (fun X' => i ∈ X')).card =
        (A0.filter (fun X => (e.symm i).1 ∈ X)).card := by
      have heq : B.filter (fun X' => i ∈ X') = (A0.filter (fun X => (e.symm i).1 ∈ X)).image φ := by
        ext X'
        simp only [B, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨X, hX, rfl⟩, hiX⟩
          exact ⟨X, ⟨hX, (hφ_mem X i).mp hiX⟩, rfl⟩
        · rintro ⟨X, ⟨hX, haX⟩, rfl⟩
          exact ⟨⟨X, hX, rfl⟩, (hφ_mem X i).mpr haX⟩
      rw [heq]
      exact Finset.card_image_of_injOn (hφ_inj.mono (by intro X hX; exact (Finset.mem_filter.mp hX).1))
    rw [hBcard, hBfreq, hfreq_eq] at hi
    have hle_q : (A.card : ℚ) ≤ (A0.card : ℚ) := by exact_mod_cast hcard_le
    linarith

end OMA.R_UnionClosed_union_closed_R5
