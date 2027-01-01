import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1
import Mathlib

/-!
# Erdős-Faber-Lovász for linear spaces with four large blocks

We prove `OMA.R_Erdos19_erdos_19_R2_H1_R1.H2`, establishing that every finite complete linear space
on `Fin n` with exactly four large blocks (blocks of cardinality at least 3) admits a proper
`n`-edge-coloring.

The proof works uniformly for all orders `n` via matching extension and Vizing's theorem
(`VizingCore.vizing_theorem`):
1. Given a proper `m`-coloring of the four large blocks with color supports `S c` and edge-disjoint
   matchings `M c` in the 2-edge complement graph avoiding `S c`, if every vertex `v` satisfies
   `m ≤ ∑_{B ∋ v} (|B| - 1) + cov M v`, then the remaining 2-edge graph has maximum degree at most
   `n - m - 1`, so `VizingCore.vizing_theorem` colors it with the remaining `n - m` colors.
2. If all four large blocks pairwise intersect (`K_4` intersection graph), they form either a
   4-star (Type I), a 3-star plus transversal (Type II), or six distinct pairwise intersections
   (Type III). Each type admits an explicit closed-form `m = 4` matching family using circle-method
   factorizations on the outside vertex set `Z`.
3. If two large blocks are disjoint (`B₀ ∩ B₁ = ∅`), assigning them the same color gives `m = 3`
   supports `S 0 = B₀ ∪ B₁`, `S 1 = B₂`, `S 2 = B₃`, where only `Z` (demand 3) and degree-1 vertices
   of size-3 blocks (demand 1) require coverage. A balanced 3-stage matching construction covers all
   demands with zero leftover deficit.
-/

open Finset renaming mem_sdiff → md, mem_filter → mf, mem_inter → mb, mem_union → mOr, mem_union_left → inL, mem_union_right → inR
open Finset renaming mem_image → mi, mem_univ → iu, mem_erase → meS, mem_insert → mI, mem_singleton → m1, card_pos → posC
open Finset renaming card_le_card → monoC, card_union_of_disjoint → unionC, card_sdiff_add_card_eq_card → diffC, card_sdiff_add_card_inter → partC, card_insert_of_notMem → insC, card_le_one → leOne
open Finset renaming disjoint_left → dL, disjoint_right → dR, not_nonempty_iff_eq_empty → noPt, singleton_subset_iff → subOne, notMem_empty → outZero, inter_subset_left → capL
open Finset renaming univ → Ω
open List renaming finRange → fins, mem_finRange → memFins, all_eq_true → allT, any_eq_true → anyT, mem_toFinset → mSet
open Matrix renaming cons_val_zero → at0, cons_val_one → at1, cons_val_two → at2, cons_val_three → at3
open Bool renaming and_eq_true → andT, or_eq_true → orT, false_or → falseOr
open Function renaming Injective → Inj

open _root_ renaming Fin → Ix
namespace E19H2Proof

abbrev Vs (n : ℕ) := Finset (Ix n)
abbrev Sys (n : ℕ) := Finset (Vs n)
abbrev B4 (n : ℕ) := Ix 4 → Vs n
abbrev Large {n} (B : B4 n) := ∀ i, 3 ≤ (B i).card
abbrev Thin {n} (B : B4 n) := ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1

open Finset
open scoped Classical Finset
open _root_ renaming Disjoint → Dj

section MatchFramework

/-- A family of `m` edge-disjoint matchings of 2-edges in the complement of `ℋ`,
with color `c` avoiding vertex set `S c`. -/
structure MatchFamily {n m : ℕ} (ℋ : Sys n) (S : Ix m → Vs n) where
  M : Ix m → Sys n
  card_two : ∀ c, ∀ e ∈ M c, #e = 2
  not_sub : ∀ c, ∀ e ∈ M c, ∀ B ∈ ℋ, ¬ e ⊆ B
  avoids : ∀ c, ∀ e ∈ M c, Dj e (S c)
  is_match : ∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → Dj e₁ e₂
  edge_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Dj (M c₁) (M c₂)

variable {n m : ℕ} {ℋ : Sys n} {S : Ix m → Vs n}

/-- Whether vertex `v` is covered by matching `c`. -/
def isMatched (F : MatchFamily ℋ S) (c : Ix m) (v : Ix n) : Prop :=
  ∃ e ∈ F.M c, v ∈ e

/-- Number of matchings covering vertex `v`. -/
noncomputable def cov (F : MatchFamily ℋ S) (v : Ix n) : ℕ :=
  #{c | isMatched F c v}

/-- The empty matching family. -/
def emptyMF (ℋ : Sys n) (S : Ix m → Vs n) :
    MatchFamily ℋ S := by
  refine ⟨λ _ ↦ ∅, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

lemma isMatched_emptyMF (c : Ix m) (v : Ix n) : ¬ isMatched (emptyMF ℋ S) c v := by
  simp [isMatched, emptyMF]

/-- Insert one 2-edge `{u, v}` into color `c` of a matching family. -/
noncomputable def addEdge (F : MatchFamily ℋ S) (c : Ix m) (u v : Ix n) (huv : u ≠ v)
    (hnotB : ∀ B ∈ ℋ, ¬ (u ∈ B ∧ v ∈ B)) (huS : u ∉ S c) (hvS : v ∉ S c)
    (huF : ¬ isMatched F c u) (hvF : ¬ isMatched F c v) (hnew : ∀ c', {u, v} ∉ F.M c') :
    MatchFamily ℋ S where
  M c' := if c' = c then insert {u, v} (F.M c') else F.M c'
  card_two := by grind [F.card_two, card_pair]
  not_sub := by grind [F.not_sub]
  avoids := by grind [F.avoids, dL]
  is_match := by grind [F.is_match, isMatched, dL]
  edge_disj := by grind [F.edge_disj, dL]

lemma isMatched_addEdge_iff (F : MatchFamily ℋ S) (c : Ix m) (u v : Ix n)
    (huv hnotB huS hvS huF hvF hnew) (c' : Ix m) (x : Ix n) :
    isMatched (addEdge F c u v huv hnotB huS hvS huF hvF hnew) c' x ↔
      isMatched F c' x ∨ (c' = c ∧ (x = u ∨ x = v)) := by
  by_cases c' = c <;> simp_all [isMatched, addEdge, or_comm]

/-- Union of two vertex-disjoint (per color) and edge-disjoint (globally) matching families. -/
def unionMF (F₁ F₂ : MatchFamily ℋ S)
    (vD : ∀ c v, ¬ (isMatched F₁ c v ∧ isMatched F₂ c v))
    (eD : ∀ c₁ c₂, Dj (F₁.M c₁) (F₂.M c₂)) :
    MatchFamily ℋ S where
  M c := F₁.M c ∪ F₂.M c
  card_two := by grind [F₁.card_two, F₂.card_two]
  not_sub := by grind [F₁.not_sub, F₂.not_sub]
  avoids := by grind [F₁.avoids, F₂.avoids]
  is_match := by
    have := F₁.is_match; have := F₂.is_match; simp only [dL, isMatched] at *; grind
  edge_disj := by
    have := F₁.edge_disj; have := F₂.edge_disj; simp only [dL] at *; grind

lemma isMatched_unionMF_iff (F₁ F₂ : MatchFamily ℋ S) (vD) (eD) (c : Ix m) (v : Ix n) :
    isMatched (unionMF F₁ F₂ vD eD) c v ↔ isMatched F₁ c v ∨ isMatched F₂ c v := by
  simp [isMatched, unionMF, or_and_right, exists_or]

lemma cov_unionMF (F₁ F₂ : MatchFamily ℋ S) (vD) (eD) (v : Ix n) :
    cov (unionMF F₁ F₂ vD eD) v = cov F₁ v + cov F₂ v := by
  simp only [cov, isMatched_unionMF_iff, filter_or]
  exact unionC (by grind [dL])

/-- Vizing glue: if `colL` properly `m`-colors `ℋ = L.filter (3 ≤ ·.card)` with supports
`S c` and `F` is a `MatchFamily ℋ S` satisfying the vertex coverage bound
`∀ v, m ≤ (∑ B ∈ ℋ.filter (v ∈ ·), (B.card - 1)) + cov F v`, then `L` is `n`-colorable. -/
lemma color_of_matchFamily (hm : m ≤ n)
    (L : Sys n)
    (hsize : ∀ a ∈ L, 2 ≤ #a)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (colL : Vs n → Ix m)
    (hcolL : ∀ A ∈ L.filter (λ a ↦ 3 ≤ #a), ∀ B ∈ L.filter (λ a ↦ 3 ≤ #a),
      A ≠ B → (A ∩ B).Nonempty → colL A ≠ colL B)
    (S : Ix m → Vs n)
    (hS : ∀ A ∈ L.filter (λ a ↦ 3 ≤ #a), A ⊆ S (colL A))
    (F : MatchFamily (L.filter (λ a ↦ 3 ≤ #a)) S)
    (hcov_deg : ∀ v : Ix n,
      m ≤ (∑ B ∈ (L.filter (λ a ↦ 3 ≤ #a)).filter (λ B ↦ v ∈ B), (#B - 1)) + cov F v) :
    ∃ c : L → Ix n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let G := {e ∈ L | #e = 2 ∧ ∀ c, e ∉ F.M c}
  have ⟨g, hg, hG⟩ := OptMCVC.VizingCore.vizing_theorem (G := G) (k := n - m) (by grind) λ v ↦ by
    choose! E hE using λ c (h : isMatched F c v) => h
    let U := {e ∈ G | v ∈ e} ∪ (({c | isMatched F c v} : Finset _).image E ∪
        {e ∈ L.filter (3 ≤ #·) | v ∈ e})
    have hU : ∀ e ∈ U, v ∈ e ∧ (#e = 2 ∧ (e ∈ L ∨ ∃ c, e ∈ F.M c) ∨ e ∈ L ∧ 3 ≤ #e) := by
      have := F.card_two
      intro e h
      simp only [mOr, mi, mf, iu, true_and, G, U] at h ⊢
      grind
    have key : ∑ e ∈ U, (#e - 1) ≤ #(Ω.erase v) := by
      rw [← sum_congr rfl λ e h ↦ card_erase_of_mem (hU e h).1, ← card_biUnion]
      · exact monoC λ x ↦ by simp; tauto
      intro a ha b hb h
      have ⟨va, ha⟩ := hU a ha
      have ⟨vb, hb⟩ := hU b hb
      refine dL.2 λ w x y ↦ ?_
      rw [meS] at x y
      have q : #{v, w} = 2 := card_pair x.1.symm
      have hp : {v, w} ⊆ a := insert_subset va (subOne.2 x.2)
      have hr : {v, w} ⊆ b := insert_subset vb (subOne.2 y.2)
      have hq (e : Vs n) (i : {v, w} ⊆ e) (j : #e = 2) := eq_of_subset_of_card_le i (by omega)
      have hl := monoC (subset_inter hp hr)
      rcases ha with ⟨u, i | ⟨c, i⟩⟩ | i <;> rcases hb with ⟨t, j | ⟨d, j⟩⟩ | j <;> first
        | exact h ((hq a hp u).symm.trans (hq b hr t))
        | exact F.not_sub c a i b (mf.2 j) (hq a hp u ▸ hr)
        | exact F.not_sub d b j a (mf.2 i) (hq b hr t ▸ hp)
        | have := hlin a (by tauto) b (by tauto) h; omega
    rw [sum_union, sum_union, sum_image, sum_const_nat (m := 1), sum_const_nat (m := 1)] at key
    · have := hcov_deg v
      simp [cov] at *
      have := v.pos
      show #{e ∈ G | v ∈ e} + 1 ≤ _
      omega
    any_goals simp only [mf, G]; grind
    · grind [F.card_two]
    · exact λ c h d i e ↦ by_contra λ j ↦ dL.1 (F.edge_disj c d j)
        (hE c (by simpa using h)).1 (e ▸ (hE d (by simpa using i)).1)
    · refine dL.2 λ e i j ↦ ?_
      simp at i j
      obtain ⟨c, h, rfl⟩ := i
      have := F.card_two c _ (hE c h).1
      omega
    · refine dL.2 λ e i j ↦ ?_
      simp [G] at i j
      obtain ⟨c, h, rfl⟩ | j := j
      · exact i.1.2.2 c (hE c h).1
      omega
  have : ∀ e : L, ∃ k : Ix n, (3 ≤ #e.1 ∧ k.1 = colL e) ∨ (∃ c, e.1 ∈ F.M c ∧ k.1 = c) ∨
      ∃ c, g e = some c ∧ k.1 = m + c := by
    intro ⟨e, h⟩
    have := hsize e h
    by_cases i : 3 ≤ #e
    · exact ⟨⟨colL e, by omega⟩, by simp [i]⟩
    by_cases j : ∃ c, e ∈ F.M c
    · have ⟨c, j⟩ := j
      exact ⟨⟨c, by omega⟩, .inr (.inl ⟨c, j, rfl⟩)⟩
    have : e ∈ G := mf.2 ⟨h, by omega, by tauto⟩
    rw [← hG] at this
    have ⟨c, k⟩ := Option.isSome_iff_exists.1 (mf.1 this).2
    exact ⟨⟨m + c, by omega⟩, .inr (.inr ⟨c, k, rfl⟩)⟩
  choose f hf using this
  refine ⟨f, λ A B h ⟨v, i⟩ e ↦ ?_⟩
  have h : A.1 ≠ B := by grind
  have ⟨i, j⟩ := mb.1 i
  replace e := congrArg Fin.val e
  rcases hf A with ⟨p, q⟩ | ⟨c, p, q⟩ | ⟨c, p, q⟩ <;>
    rcases hf B with ⟨r, s⟩ | ⟨d, r, s⟩ | ⟨d, r, s⟩ <;> try omega
  · exact hcolL A (by simp [*]) B (by simp [*]) h ⟨v, by simp [*]⟩ (Fin.ext (by omega))
  · exact dL.1 (F.avoids d B r) j ((Fin.ext (by omega) : colL A = d) ▸ hS A (by simp [*]) i)
  · exact dL.1 (F.avoids c A p) i ((Fin.ext (by omega) : colL B = c) ▸ hS B (by simp [*]) j)
  · exact dL.1 (F.is_match c A p B ((Fin.ext (by omega) : d = c) ▸ r) h) i j
  · exact dL.1 (hg.2 A B c p ((Fin.ext (by omega) : d = c) ▸ r) h) i j

end MatchFramework

section CircleFactorization

variable {n m : ℕ} {ℋ : Sys n} {S : Ix m → Vs n}

/-- Circle method: for odd `#Y ≥ m`, color `c` pairs `i` with `2c - i` in `Y ≃ ZMod #Y`
and the remaining vertex with the outside vertex `P c`. -/
lemma circleOdd (Y : Vs n) (P : Ix m → Ix n) (hB : ∀ B ∈ ℋ, Dj Y B)
    (hS : ∀ c, Dj Y (S c)) (hP : ∀ c, P c ∉ Y) (hQ : ∀ c, P c ∉ S c) (ho : #Y % 2 = 1)
    (hm : m ≤ #Y) : ∃ F : MatchFamily ℋ S, (∀ c v, isMatched F c v ↔ v ∈ Y ∨ v = P c) ∧
      ∀ c, ∀ e ∈ F.M c, ∃ x ∈ e, x ∈ Y := by
  have : NeZero #Y := ⟨by omega⟩
  obtain ⟨a, hY, hi, hs⟩ : ∃ a : ZMod #Y → Ix n, (∀ i, a i ∈ Y) ∧ (∀ i j, a i = a j → i = j) ∧
      ∀ v ∈ Y, ∃ i, a i = v := by
    let e : ZMod #Y ≃ Y := Fintype.equivOfCardEq (by simp)
    exact ⟨λ i ↦ e i, by simp, by simp, λ v h ↦ ⟨e.symm ⟨v, h⟩, by simp⟩⟩
  have hu (i j : ZMod #Y) : i = j ∨ 2 * i ≠ 2 * j := or_iff_not_imp_right.2 λ h ↦
    ((ZMod.isUnit_iff_coprime 2 _).2 (by simpa [Nat.odd_iff])).mul_left_cancel (not_not.1 h)
  have hc : ∀ c d : Ix m, (c.1 : ZMod #Y) = d.1 → c = d := λ c d h ↦ by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext h
  let g (c : Ix m) (i : ZMod #Y) := if i = c.1 then P c else a (2 * c.1 - i)
  simp only [dL] at hB hS
  refine ⟨⟨λ c ↦ Ω.image λ i ↦ {a i, g c i}, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [mi]
    rintro c _ ⟨i, -, rfl⟩
    exact card_pair (by grind [hu i c.1])
  · simp only [mi]
    rintro c _ ⟨i, -, rfl⟩
    grind
  · simp only [mi, dL]
    rintro c _ ⟨i, -, rfl⟩
    grind
  · simp only [mi, dL]
    rintro c _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
    grind
  · simp only [mi, dL]
    rintro c d h _ ⟨i, -, rfl⟩ ⟨j, -, k⟩
    have : a j ∈ ({a i, g c i} : Finset _) := k ▸ by simp
    have : g d j ∈ ({a i, g c i} : Finset _) := k ▸ by simp
    have : g c i ∈ ({a j, g d j} : Finset _) := k ▸ by simp
    clear k
    grind [hu c.1 d.1, hu i c.1, hu j d.1]
  · simp only [isMatched, mi]
    refine λ c v ↦ ⟨by grind, ?_⟩
    rintro (h | h)
    · obtain ⟨i, rfl⟩ := hs v h
      exact ⟨_, ⟨i, iu _, rfl⟩, by simp⟩
    · exact ⟨_, ⟨c.1, iu _, rfl⟩, by simp [g, h]⟩
  · simp only [mi]
    grind

/-- Extend a matching family on `V \ Z` to cover all of `Z` when `z ≥ m` is odd or `z ≥ m + 1` is even.
For odd `z ≥ m`, each color `c` pairs its unique uncovered `Z`-vertex with a supplied free vertex `w c ∈ V \ (Z ∪ S c)`. -/
lemma circleZFamily (ℋ : Sys n)
    (S : Ix m → Vs n) (Z : Vs n)
    (hZ_disj_B : ∀ B ∈ ℋ, Dj Z B)
    (hZ_disj_S : ∀ c, Dj Z (S c))
    (w : Ix m → Ix n)
    (hw_notZ : ∀ c, w c ∉ Z)
    (hw_notS : ∀ c, w c ∉ S c)
    (hbig : (#Z % 2 = 1 ∧ m ≤ #Z) ∨ (#Z % 2 = 0 ∧ m + 1 ≤ #Z)) :
    ∃ F : MatchFamily ℋ S,
      (∀ v ∈ Z, ∀ c, isMatched F c v) ∧
      (∀ c v, v ∉ Z → isMatched F c v → #Z % 2 = 1 ∧ v = w c) ∧
      (∀ c, ∀ e ∈ F.M c, ∃ x ∈ e, x ∈ Z) := by
  obtain h | h := hbig
  · have ⟨F, a, b⟩ := circleOdd Z w hZ_disj_B hZ_disj_S hw_notZ hw_notS h.1 h.2
    exact ⟨F, by grind, by grind, b⟩
  have ⟨p, q⟩ := posC.1 (by omega : 0 < #Z)
  have := card_erase_of_mem q
  have ⟨F, a, b⟩ := circleOdd (ℋ := ℋ) (S := S) (Z.erase p) (λ _ ↦ p)
    (λ B h ↦ (hZ_disj_B B h).mono_left (erase_subset ..))
    (λ c ↦ (hZ_disj_S c).mono_left (erase_subset ..)) (by simp)
    (λ c ↦ dL.1 (hZ_disj_S c) q) (by omega) (by omega)
  exact ⟨F, by grind, by grind, by grind⟩

end CircleFactorization

section ExplicitLists

/-- Build a `MatchFamily` from an explicit `Fin m → List (Fin n × Fin n)`. -/
noncomputable def mfOfPairs {n m : ℕ} (ℋ : Sys n)
    (S : Ix m → Vs n)
    (L : Ix m → List (Ix n × Ix n))
    (hne : ∀ c, ∀ p ∈ L c, p.1 ≠ p.2)
    (hnotB : ∀ c, ∀ p ∈ L c, ∀ B ∈ ℋ, ¬ (p.1 ∈ B ∧ p.2 ∈ B))
    (hav : ∀ c, ∀ p ∈ L c, p.1 ∉ S c ∧ p.2 ∉ S c)
    (hmatch : ∀ c, ∀ p ∈ L c, ∀ q ∈ L c,
      ({p.1, p.2} : Vs n) ≠ {q.1, q.2} → Dj ({p.1, p.2} : Vs n) {q.1, q.2})
    (eD : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ p ∈ L c₁, ∀ q ∈ L c₂,
      ({p.1, p.2} : Vs n) ≠ {q.1, q.2}) :
    MatchFamily ℋ S where
  M := λ c ↦ (L c).toFinset.image (λ p ↦ ({p.1, p.2} : Vs n))
  card_two := λ c e he ↦ by
    obtain ⟨p, hp, rfl⟩ := mi.mp he
    exact card_pair (hne c p (mSet.mp hp))
  not_sub := λ c e he B hB hL ↦ by
    obtain ⟨p, hp, rfl⟩ := mi.mp he
    exact hnotB c p (mSet.mp hp) B hB ⟨hL (by simp), hL (by simp)⟩
  avoids := λ c e he ↦ by
    obtain ⟨p, hp, rfl⟩ := mi.mp he
    have ⟨h1, h2⟩ := hav c p (mSet.mp hp)
    rw [dL]; intro x hx
    simp only [mI, m1] at hx
    rcases hx with rfl | rfl <;> assumption
  is_match := λ c e₁ h₁ e₂ h₂ hne_e ↦ by
    obtain ⟨p, hp, rfl⟩ := mi.mp h₁
    obtain ⟨q, hq, rfl⟩ := mi.mp h₂
    exact hmatch c p (mSet.mp hp) q (mSet.mp hq) hne_e
  edge_disj := λ c₁ c₂ hne_c ↦ by
    rw [dL]; intro e h₁ h₂
    obtain ⟨p, hp, rfl⟩ := mi.mp h₁
    have ⟨q, hq, heq⟩ := mi.mp h₂
    exact eD c₁ c₂ hne_c p (mSet.mp hp) q (mSet.mp hq) heq.symm

lemma matched_pairs {n m : ℕ} {ℋ : Sys n}
    {S : Ix m → Vs n} {L : Ix m → List (Ix n × Ix n)}
    (hne hnotB hav hmatch eD) (c : Ix m) (v : Ix n) :
    isMatched (mfOfPairs ℋ S L hne hnotB hav hmatch eD) c v ↔
      ∃ p ∈ L c, v = p.1 ∨ v = p.2 := by
  unfold isMatched mfOfPairs; dsimp only
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨p, hp, rfl⟩ := mi.mp he
    simp only [mI, m1] at hv
    exact ⟨p, mSet.mp hp, hv⟩
  · rintro ⟨p, hp, hv⟩
    refine ⟨{p.1, p.2}, mem_image_of_mem _ (mSet.mpr hp), ?_⟩
    simp only [mI, m1]; exact hv

lemma cov_ge_of_isMatched_one {n m : ℕ} {ℋ : Sys n}
    {S : Ix m → Vs n} {F : MatchFamily ℋ S} {v : Ix n}
    (c : Ix m) (hc : isMatched F c v) : 1 ≤ cov F v :=
  posC.mpr ⟨c, mf.mpr ⟨iu _, hc⟩⟩

lemma cov_ge_of_isMatched_two {n m : ℕ} {ℋ : Sys n}
    {S : Ix m → Vs n} {F : MatchFamily ℋ S} {v : Ix n}
    (c₁ c₂ : Ix m) (hne : c₁ ≠ c₂) (h1 : isMatched F c₁ v) (h2 : isMatched F c₂ v) :
    2 ≤ cov F v := by
  have hL : ({c₁, c₂} : Finset (Ix m)) ⊆ Ω.filter (λ c ↦ isMatched F c v) := by
    intro c hc; simp only [mI, m1] at hc
    rcases hc with rfl | rfl <;> exact mf.mpr ⟨iu _, ‹_›⟩
  calc 2 = ({c₁, c₂} : Finset (Ix m)).card := (card_pair hne).symm
    _ ≤ cov F v := monoC hL

lemma cov_eq_m_of_forall {n m : ℕ} {ℋ : Sys n}
    {S : Ix m → Vs n} {F : MatchFamily ℋ S} {v : Ix n}
    (hall : ∀ c : Ix m, isMatched F c v) : cov F v = m := by
  unfold cov
  have : Ω.filter (λ c : Ix m => isMatched F c v) = Ω := by
    ext c; simp [hall c]
  rw [this, card_univ, Fintype.card_fin]

/-- Helper for extracting distinct elements of a Finset by size. -/
lemma exists_two_of_card_ge_two {α : Type*} {s : Finset α} (h : 2 ≤ #s) :
    ∃ a b : α, a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  have ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < #s)
  exact ⟨a, b, ha, hb, hab⟩

lemma exists_three_of_card_eq_three {α : Type*} [DecidableEq α] {s : Finset α} (h : #s = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  have ⟨a, ha⟩ := posC.mp (by omega : 0 < #s)
  have h2 : (s.erase a).card = 2 := by rw [card_erase_of_mem ha, h]
  have ⟨b, c, hbc, hser⟩ := card_eq_two.mp h2
  have hba : b ≠ a := (meS.mp (hser ▸ mem_insert_self b {c})).1
  have hca : c ≠ a := (meS.mp (hser ▸ mem_insert_of_mem (mem_singleton_self c))).1
  refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_⟩
  rw [← insert_erase ha, hser]

lemma exists_four_of_card_eq_four {α : Type*} [DecidableEq α] {s : Finset α} (h : #s = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  have ⟨a, ha⟩ := posC.mp (by omega : 0 < #s)
  have h3 : (s.erase a).card = 3 := by rw [card_erase_of_mem ha, h]
  have ⟨b, c, d, hbc, hbd, hcd, hser⟩ := exists_three_of_card_eq_three h3
  have hba : b ≠ a := (meS.mp (by rw [hser]; simp : b ∈ s.erase a)).1
  have hca : c ≠ a := (meS.mp (by rw [hser]; simp : c ∈ s.erase a)).1
  have hda : d ≠ a := (meS.mp (by rw [hser]; simp : d ∈ s.erase a)).1
  refine ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, hser]

lemma pair_ne_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self b)
    have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Finset α) := h.symm ▸ mem_insert_of_mem (mem_singleton_self d)
    simp only [mI, m1] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with h1 | h1 <;> rcases hd with h2 | h2 <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | (subst h1; exact Or.inl ⟨rfl, rfl⟩) | (subst h2; exact Or.inl ⟨rfl, rfl⟩)

  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm a b

lemma ne_of_mem_notMem {α : Type*} (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∉ s) : a ≠ b :=
  λ h ↦ hb (h ▸ ha)

lemma ne_of_notMem_mem {α : Type*} (s : Finset α) {a b : α} (ha : a ∉ s) (hb : b ∈ s) : a ≠ b :=
  λ h ↦ ha (h.symm ▸ hb)

lemma card_sdiff_pair_ge {n : ℕ} {A B : Vs n} (hA : 3 ≤ #A)
    (hAB : (A ∩ B).card ≤ 1) : 2 ≤ (A \ B).card := by
  have h := partC A B
  omega

lemma pair_Z_nonZ_ne_Z_Z {α : Type*} [DecidableEq α] {Z : Finset α}
    {z₁ z₂ z₃ w : α} (hz1 : z₁ ∈ Z) (hz2 : z₂ ∈ Z) (hw : w ∉ Z) :
    ({z₁, z₂} : Finset α) ≠ {z₃, w} := by
  intro h
  have hwmem : w ∈ ({z₁, z₂} : Finset α) := h ▸ by simp
  simp only [mI, m1] at hwmem
  rcases hwmem with rfl | rfl <;> exact hw ‹_›

lemma pair_Z_nonZ_eq_iff {α : Type*} [DecidableEq α] {Z : Finset α}
    {z₁ z₂ w₁ w₂ : α} (hz1 : z₁ ∈ Z) (_hz2 : z₂ ∈ Z) (_hw1 : w₁ ∉ Z) (hw2 : w₂ ∉ Z) :
    ({z₁, w₁} : Finset α) = {z₂, w₂} ↔ z₁ = z₂ ∧ w₁ = w₂ := by
  rw [pair_ne_iff]
  constructor
  · rintro (h | ⟨h1, _⟩)
    · exact h
    · exact (hw2 (h1 ▸ hz1)).elim
  · exact Or.inl

lemma pair_disj_of_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Dj ({a, b} : Finset α) {c, d} := by
  rw [dL]; intro x hx1 hx2
  simp only [mI, m1] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> first | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl

/-- Boolean checker verifying all 5 `MatchFamily` axioms on an indexed pair table `T : Fin m → List (Fin K × Fin K)`. -/
def checkIdxTable {m K : ℕ} (neRel goodEdge : Ix K → Ix K → Bool) (avoidsRel : Ix m → Ix K → Bool)
    (T : Ix m → List (Ix K × Ix K)) : Bool :=
  (fins m).all (λ c ↦
    (T c).all (λ p ↦ neRel p.1 p.2 && goodEdge p.1 p.2 && avoidsRel c p.1 && avoidsRel c p.2) &&
    (T c).all (λ p ↦ (T c).all (λ q ↦
      (p == q) || (neRel p.1 q.1 && neRel p.1 q.2 && neRel p.2 q.1 && neRel p.2 q.2)))) &&
  (fins m).all (λ c₁ ↦ (fins m).all (λ c₂ ↦
    (c₁ == c₂) || (T c₁).all (λ p ↦ (T c₂).all (λ q ↦
      (neRel p.1 q.1 || neRel p.2 q.2) && (neRel p.1 q.2 || neRel p.2 q.1)))))

/-- Build a `MatchFamily` from an indexed pair table `T : Fin m → List (Fin K × Fin K)` whose
validity is discharged in one step by `decide` on `checkIdxTable`. -/
noncomputable def mfOfIdx {n m K : ℕ} (ℋ : Sys n)
    (S : Ix m → Vs n)
    (v : Ix K → Ix n)
    (neRel : Ix K → Ix K → Bool) (nR : ∀ a b, neRel a b = true → v a ≠ v b)
    (goodEdge : Ix K → Ix K → Bool) (hgoodEdge : ∀ a b, goodEdge a b = true → ∀ X ∈ ℋ, ¬ (v a ∈ X ∧ v b ∈ X))
    (avoidsRel : Ix m → Ix K → Bool) (havoidsRel : ∀ c a, avoidsRel c a = true → v a ∉ S c)
    (T : Ix m → List (Ix K × Ix K))
    (hcheck : checkIdxTable neRel goodEdge avoidsRel T = true) :
    MatchFamily ℋ S :=
  mfOfPairs ℋ S (λ c ↦ (T c).map (λ p ↦ (v p.1, v p.2)))
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (allT.mp h1 c (memFins c))
      have hp1 := allT.mp ((andT _ _).mp hc).1 p hp
      simp only [andT] at hp1
      exact nR p.1 p.2 hp1.1.1.1)
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r hr X hX
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (allT.mp h1 c (memFins c))
      have hp1 := allT.mp ((andT _ _).mp hc).1 p hp
      simp only [andT] at hp1
      exact hgoodEdge p.1 p.2 hp1.1.1.2 X hX)
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hc := (allT.mp h1 c (memFins c))
      have hp1 := allT.mp ((andT _ _).mp hc).1 p hp
      simp only [andT] at hp1
      exact ⟨havoidsRel c p.1 hp1.1.2, havoidsRel c p.2 hp1.2⟩)
    (by
      have h1 := (andT _ _).mp hcheck |>.1
      intro c r₁ hr₁ r₂ hr₂ hne
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr₁
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr₂
      have hpq : p ≠ q := λ h ↦ hne (by subst h; rfl)
      have hc := (allT.mp h1 c (memFins c))
      have hpqB := allT.mp (allT.mp ((andT _ _).mp hc).2 p hp) q hq
      have hfalse : (p == q) = false := beq_false_of_ne hpq
      simp only [hfalse, falseOr, andT] at hpqB
      exact pair_disj_of_ne (nR _ _ hpqB.1.1.1) (nR _ _ hpqB.1.1.2)
        (nR _ _ hpqB.1.2) (nR _ _ hpqB.2))
    (by
      have h2 := (andT _ _).mp hcheck |>.2
      intro c₁ c₂ hne r₁ hr₁ r₂ hr₂ heq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr₁
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr₂
      have hc := allT.mp (allT.mp h2 c₁ (memFins c₁)) c₂ (memFins c₂)
      have hfalse : (c₁ == c₂) = false := beq_false_of_ne hne
      simp only [hfalse, falseOr] at hc
      have hpqB := allT.mp (allT.mp hc p hp) q hq
      simp only [andT, orT] at hpqB
      rw [pair_ne_iff] at heq
      rcases heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · rcases hpqB.1 with ha | hb
        · exact nR _ _ ha h1
        · exact nR _ _ hb h2'
      · rcases hpqB.2 with ha | hb
        · exact nR _ _ ha h1
        · exact nR _ _ hb h2')

lemma isMatched_mfOfIdx_iff {n m K : ℕ} {ℋ : Sys n}
    {S : Ix m → Vs n} {v : Ix K → Ix n}
    {neRel nR goodEdge hgoodEdge avoidsRel havoidsRel T hcheck} (c : Ix m) (x : Ix n) :
    isMatched (mfOfIdx ℋ S v neRel nR goodEdge hgoodEdge avoidsRel havoidsRel T hcheck) c x ↔
      ∃ p ∈ T c, x = v p.1 ∨ x = v p.2 := by
  dsimp only [mfOfIdx]; rw [matched_pairs]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨p, hp, hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨(v p.1, v p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩

lemma isMatched_mfOfIdx_of_any {n m K : ℕ} {ℋ : Sys n}
    {S : Ix m → Vs n} {v : Ix K → Ix n}
    {neRel nR goodEdge hgoodEdge avoidsRel havoidsRel T hcheck} (c : Ix m) (a : Ix K)
    (h : (T c).any (λ p ↦ (p.1 == a) || (p.2 == a)) = true) :
    isMatched (mfOfIdx ℋ S v neRel nR goodEdge hgoodEdge avoidsRel havoidsRel T hcheck) c (v a) := by
  rw [isMatched_mfOfIdx_iff]
  have ⟨p, hp, hpa⟩ := anyT.mp h
  simp only [orT, beq_iff_eq] at hpa
  refine ⟨p, hp, ?_⟩
  rcases hpa with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma mfOfIdx_hit_subset {n m K : ℕ} {ℋ : Sys n}
    {S : Ix m → Vs n} {v : Ix K → Ix n}
    {neRel nR goodEdge hgoodEdge avoidsRel havoidsRel T hcheck}
    (W : Vs n) (inW : Ix K → Bool) (hinW : ∀ a, inW a = true → v a ∈ W)
    (hall : (fins m).all (λ c ↦ (T c).all (λ p ↦ inW p.1 || inW p.2)) = true) :
    ∀ c, ∀ e ∈ (mfOfIdx ℋ S v neRel nR goodEdge hgoodEdge avoidsRel havoidsRel T hcheck).M c,
      ∃ x ∈ e, x ∈ W := by
  intro c e he
  dsimp only [mfOfIdx, mfOfPairs] at he
  obtain ⟨r, hr, rfl⟩ := mi.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (mSet.mp hr)
  have h1 := allT.mp (allT.mp hall c (memFins c)) p hp
  rcases (orT _ _).mp h1 with h | h
  · exact ⟨v p.1, by simp, hinW p.1 h⟩
  · exact ⟨v p.2, by simp, hinW p.2 h⟩

/-- Helper: given four blocks `B : B4 n` with `ℋ = Ω.image B` and `B` injective,
the sum `∑ X ∈ ℋ.filter (v ∈ ·), (X.card - 1)` equals `∑ i : Fin 4, if v ∈ B i then (B i).card - 1 else 0`. -/
lemma sum_deg_four {n : ℕ} (B : B4 n) (injB : Inj B) (v : Ix n) :
    ∑ X ∈ (Ω.image B).filter (λ X ↦ v ∈ X), (#X - 1) =
      ∑ i : Ix 4, if v ∈ B i then #(B i) - 1 else 0 := by
  rw [sum_filter, sum_image (λ i _ j _ h ↦ injB h)]

end ExplicitLists

end E19H2Proof

namespace E19H2Proof

open Finset
open scoped Classical Finset
open _root_ renaming Disjoint → Dj

section K4Cases

/-- Helper: build `F_Z` for `m = 4` when `Z.card ≤ 4` given two distinct free pool vertices
`q0 c, q1 c ∈ V \ (Z ∪ B c)` for each `c : Fin 4` (with `q0 0, q0 1, q0 2, q0 3` or explicit cross-distinctness).
Actually, for Types I, II, III we write `solveK4_type3`, `solveK4_type2`, `solveK4_type1` directly
using `mfOfPairs`, `circleZFamily`, and `unionMF`. -/

private def type3_ne (k : ℕ) (a b : Ix 11) : Bool :=
  if a.1 < 7 + k ∧ b.1 < 7 + k then
    if a == b then false
    else if a.1 == 6 then b.1 != 0
    else if b.1 == 6 then a.1 != 0
    else true
  else false

private def type3_good (k : ℕ) (a b : Ix 11) : Bool :=
  (a.1 < 7 + k && b.1 < 7 + k) && (7 ≤ a.1 || 7 ≤ b.1)

private def type3_avoids (k : ℕ) (c : Ix 4) (a : Ix 11) : Bool :=
  (a.1 < 7 + k) &&
  match a.1 with
  | 0 => c == 2 || c == 3
  | 1 => c == 1 || c == 3
  | 2 => c == 1 || c == 2
  | 3 => c == 0 || c == 3
  | 4 => c == 0 || c == 2
  | 5 => c == 0 || c == 1
  | 6 => c == 3
  | _ => true

private def type3_Tz1 : Ix 4 → List (Ix 11 × Ix 11) :=
  ![ [(7, 5)], [(7, 2)], [(7, 0)], [(7, 3)] ]

private def type3_Tz2 : Ix 4 → List (Ix 11 × Ix 11) :=
  ![ [(7, 8)], [(7, 1), (8, 2)], [(7, 0), (8, 4)], [(7, 3), (8, 1)] ]

private def type3_Tz3 : Ix 4 → List (Ix 11 × Ix 11) :=
  ![ [(8, 9), (7, 4)], [(7, 9), (8, 2)], [(7, 8), (9, 4)], [(7, 1), (8, 3), (9, 6)] ]

private def type3_Tz4 : Ix 4 → List (Ix 11 × Ix 11) :=
  ![ [(7, 8), (9, 4), (10, 5)], [(9, 10), (7, 1), (8, 2)], [(7, 9), (8, 0), (10, 4)], [(8, 10), (7, 3), (9, 1)] ]

private def type3_covZ (k : ℕ) (T : Ix 4 → List (Ix 11 × Ix 11)) : Bool :=
  (fins 4).all (λ r ↦ !(r.1 < k) ||
    (fins 4).all (λ c ↦ (T c).any (λ q ↦ q.1.1 == 7 + r.1 || q.2.1 == 7 + r.1)))

private def type3_hitZ (k : ℕ) (T : Ix 4 → List (Ix 11 × Ix 11)) : Bool :=
  (fins 4).all (λ c ↦ (T c).all (λ q ↦ (7 ≤ q.1.1 && q.1.1 < 7 + k) || (7 ≤ q.2.1 && q.2.1 < 7 + k)))

private def type3_coreOk (o2 : Bool) (k : ℕ) (T : Ix 4 → List (Ix 11 × Ix 11)) : Bool :=
  let ok (c : Ix 4) (a : Ix 11) : Bool :=
    (7 ≤ a.1 && a.1 < 7 + k) ||
    match c.1 with
    | 0 => a.1 < 6 && a.1 != 3
    | 1 => a.1 < 6 && a.1 != 5
    | 2 => a.1 < 6 && a.1 != 2
    | _ => o2 || (a.1 < 6 && a.1 != 0)
  (fins 4).all (λ c ↦ (T c).all (λ q ↦ ok c q.1 && ok c q.2))

private lemma chk_t3_z1 : checkIdxTable (type3_ne 1) (type3_good 1) (type3_avoids 1) type3_Tz1 = true ∧
    type3_covZ 1 type3_Tz1 = true ∧ type3_hitZ 1 type3_Tz1 = true ∧ type3_coreOk false 1 type3_Tz1 = true := by decide

private lemma chk_t3_z2 : checkIdxTable (type3_ne 2) (type3_good 2) (type3_avoids 2) type3_Tz2 = true ∧
    type3_covZ 2 type3_Tz2 = true ∧ type3_hitZ 2 type3_Tz2 = true ∧ type3_coreOk false 2 type3_Tz2 = true := by decide

private lemma chk_t3_z3 : checkIdxTable (type3_ne 3) (type3_good 3) (type3_avoids 3) type3_Tz3 = true ∧
    type3_covZ 3 type3_Tz3 = true ∧ type3_hitZ 3 type3_Tz3 = true ∧ type3_coreOk true 3 type3_Tz3 = true := by decide

private lemma chk_t3_z4 : checkIdxTable (type3_ne 4) (type3_good 4) (type3_avoids 4) type3_Tz4 = true ∧
    type3_covZ 4 type3_Tz4 = true ∧ type3_hitZ 4 type3_Tz4 = true ∧ type3_coreOk false 4 type3_Tz4 = true := by decide

private lemma chk_t3_z3_t2 : (type3_Tz3 3).any (λ p ↦ (p.1 == 6) || (p.2 == 6)) = true := by decide

private lemma type3_build_idx {n : ℕ} (B : B4 n)
    (Z : Vs n) (p : Ix 6 → Ix n) (t2 : Ix n)
    (mkCore : Bool → MatchFamily (Ω.image B) B)
    (xo : Ix 4 → Option (Ix n))
    (hZB : ∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i)
    (hp_inj : Inj p)
    (hp_notZ : ∀ a : Ix 6, p a ∉ Z)
    (hp_av : ∀ (c : Ix 4) (a : Ix 6),
      (match a.1 with | 0 => c == 2 || c == 3 | 1 => c == 1 || c == 3 | 2 => c == 1 || c == 2
                      | 3 => c == 0 || c == 3 | 4 => c == 0 || c == 2 | _ => c == 0 || c == 1) = true →
      p a ∉ B c)
    (ht2_n3 : t2 ∉ B 3) (ht2_notZ : t2 ∉ Z) (ht2_ne_p : ∀ a : Ix 6, a.1 ≠ 0 → t2 ≠ p a)
    (ht2_eq : ∀ x, xo 2 = some x → t2 = x)
    (hcore_notZ : ∀ o2 c, ∀ e ∈ (mkCore o2).M c, ∀ v ∈ e, v ∉ Z)
    (hcore_cov : ∀ o2 (i : Ix 4) x, xo i = some x → (o2 = false ∨ i ≠ 2) → 1 ≤ cov (mkCore o2) x)
    (hcore_free_p : ∀ o2 (c : Ix 4) (a : Ix 6),
      (match c.1 with | 0 => a.1 != 3 | 1 => a.1 != 5 | 2 => a.1 != 2 | _ => a.1 != 0) = true →
      ¬ isMatched (mkCore o2) c (p a))
    (hcore_m3_empty : ∀ v, ¬ isMatched (mkCore true) 3 v)
    (cS : ∀ F : MatchFamily (Ω.image B) B,
      (∀ v ∈ Z, ∀ c : Ix 4, isMatched F c v) →
      (∀ i : Ix 4, ∀ x, xo i = some x → 1 ≤ cov F x) →
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ((Ω.image B).filter (λ X ↦ v ∈ X)), (#X - 1)) + cov F v)
    (o2 : Bool) (k : ℕ) (zs : Ix 4 → Ix n)
    (hzZ : ∀ r : Ix 4, r.1 < k → zs r ∈ Z)
    (hzne : ∀ r s : Ix 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s)
    (hZsub : ∀ v ∈ Z, ∃ r : Ix 4, r.1 < k ∧ v = zs r)
    (T : Ix 4 → List (Ix 11 × Ix 11))
    (hchk : checkIdxTable (type3_ne k) (type3_good k) (type3_avoids k) T = true)
    (hcovZ : type3_covZ k T = true)
    (hhitB : type3_hitZ k T = true)
    (hcoreB : type3_coreOk o2 k T = true)
    (hextra : o2 = true → (T 3).any (λ q ↦ (q.1 == 6) || (q.2 == 6)) = true) :
    ∃ F : MatchFamily (Ω.image B) B,
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ((Ω.image B).filter (λ X ↦ v ∈ X)), (#X - 1)) + cov F v := by
  let ℋ := Ω.image B
  let mkV (a : Ix 11) : Ix n :=
    if h6 : a.1 < 6 then p ⟨a.1, h6⟩
    else if a.1 = 6 then t2
    else zs ⟨a.1 - 7, by omega⟩
  have lt₆ : ∀ a : Ix 11, (h : a.1 < 6) → mkV a = p ⟨a.1, h⟩ := λ a h ↦ by dsimp only [mkV]; exact dif_pos h
  have hmkV_6 : mkV 6 = t2 := by dsimp only [mkV]; simp
  have hmkV_ge7 : ∀ a : Ix 11, 7 ≤ a.1 → mkV a = zs ⟨a.1 - 7, by omega⟩ := λ a h ↦ by
    dsimp only [mkV]; rw [dif_neg (by omega), if_neg (by omega)]
  have vZ : ∀ a : Ix 11, 7 ≤ a.1 → a.1 < 7 + k → mkV a ∈ Z := λ a h1 h2 ↦ by
    rw [hmkV_ge7 a h1]; exact hzZ ⟨a.1 - 7, by omega⟩ (by dsimp only; omega)
  have hmkV_notZ : ∀ a : Ix 11, a.1 < 7 → mkV a ∉ Z := λ a ha ↦ by
    by_cases h6 : a.1 < 6
    · rw [lt₆ a h6]; exact hp_notZ ⟨a.1, h6⟩
    · have ha6 : a = 6 := Fin.ext (by omega); subst ha6; rw [hmkV_6]; exact ht2_notZ
  have hmkNe : ∀ a b : Ix 11, type3_ne k a b = true → mkV a ≠ mkV b := by
    intro a b hne
    dsimp only [type3_ne] at hne
    by_cases hab : a.1 < 7 + k ∧ b.1 < 7 + k
    · rw [if_pos hab] at hne
      by_cases heq : a = b
      · simp [heq] at hne
      · have hbeq : (a == b) = false := beq_false_of_ne heq
        rw [if_neg (by simp [hbeq])] at hne
        by_cases ha6 : a.1 = 6
        · rw [if_pos (by simp [ha6])] at hne
          have hne0 : b.1 ≠ 0 := by simpa using hne
          have hae : a = 6 := Fin.ext ha6
          subst hae
          by_cases hb7 : b.1 < 7
          · have hb6' : b.1 < 6 := by have : b.1 ≠ 6 := λ h ↦ heq (Fin.ext h.symm); omega
            rw [hmkV_6, lt₆ b hb6']; exact ht2_ne_p ⟨b.1, hb6'⟩ (by dsimp only; exact hne0)
          · exact ne_of_notMem_mem Z (hmkV_notZ 6 (by decide)) (vZ b (by omega) hab.2)
        · rw [if_neg (by simp [ha6])] at hne
          by_cases hb6 : b.1 = 6
          · rw [if_pos (by simp [hb6])] at hne
            have hne0 : a.1 ≠ 0 := by simpa using hne
            have hbe : b = 6 := Fin.ext hb6
            subst hbe
            by_cases ha7 : a.1 < 7
            · have ha6' : a.1 < 6 := by omega
              rw [hmkV_6, lt₆ a ha6']; exact (ht2_ne_p ⟨a.1, ha6'⟩ (by dsimp only; exact hne0)).symm
            · exact ne_of_mem_notMem Z (vZ a (by omega) hab.1) (hmkV_notZ 6 (by decide))
          · by_cases ha7 : a.1 < 7 <;> by_cases hb7 : b.1 < 7
            · have ha6' : a.1 < 6 := by omega
              have hb6' : b.1 < 6 := by omega
              rw [lt₆ a ha6', lt₆ b hb6']
              exact hp_inj.ne (λ h ↦ heq (Fin.ext (by simpa using congrArg Fin.val h)))
            · exact ne_of_notMem_mem Z (hmkV_notZ a ha7) (vZ b (by omega) hab.2)
            · exact ne_of_mem_notMem Z (vZ a (by omega) hab.1) (hmkV_notZ b hb7)
            · rw [hmkV_ge7 a (by omega), hmkV_ge7 b (by omega)]
              exact hzne ⟨a.1 - 7, by omega⟩ ⟨b.1 - 7, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                (λ h ↦ heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
    · rw [if_neg hab] at hne; simp at hne
  have hmkGood : ∀ a b : Ix 11, type3_good k a b = true → ∀ X ∈ ℋ, ¬ (mkV a ∈ X ∧ mkV b ∈ X) := by
    intro a b hg X hX
    simp only [type3_good, andT, orT, decide_eq_true_eq] at hg
    obtain ⟨i, _, rfl⟩ := mi.mp hX
    rcases hg.2 with ha7 | hb7
    · exact λ ⟨h1, _⟩ ↦ hZB _ (vZ a ha7 hg.1.1) i h1
    · exact λ ⟨_, h2⟩ ↦ hZB _ (vZ b hb7 hg.1.2) i h2
  have hmkAv : ∀ c : Ix 4, ∀ a : Ix 11, type3_avoids k c a = true → mkV a ∉ B c := by
    intro c a hav
    simp only [type3_avoids, andT, decide_eq_true_eq] at hav
    by_cases ha6 : a.1 < 6
    · rw [lt₆ a ha6]
      have hcond := hav.2
      have hpa : (match a.1 with
        | 0 => c == 2 || c == 3 | 1 => c == 1 || c == 3 | 2 => c == 1 || c == 2
        | 3 => c == 0 || c == 3 | 4 => c == 0 || c == 2 | _ => c == 0 || c == 1) = true := by
        rcases a with ⟨av, _⟩; dsimp only at ha6 hcond ⊢
        match av with
        | 0 => exact hcond | 1 => exact hcond | 2 => exact hcond
        | 3 => exact hcond | 4 => exact hcond | 5 => exact hcond
        | _ + 6 => omega
      exact hp_av c ⟨a.1, ha6⟩ hpa
    · by_cases ha7 : a.1 = 6
      · have hae : a = 6 := Fin.ext ha7; subst hae
        have hc3 : c = 3 := by simpa using hav.2
        subst hc3; rw [hmkV_6]; exact ht2_n3
      · exact hZB _ (vZ a (by omega) hav.1) c
  let FZ := mfOfIdx ℋ B mkV (type3_ne k) hmkNe (type3_good k) hmkGood (type3_avoids k) hmkAv T hchk
  have hhit : ∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z :=
    mfOfIdx_hit_subset Z (λ a ↦ 7 ≤ a.1 && a.1 < 7 + k)
      (λ a ha ↦ by simp only [andT, decide_eq_true_eq] at ha; exact vZ a ha.1 ha.2) hhitB
  have vD : ∀ c v, ¬ (isMatched (mkCore o2) c v ∧ isMatched FZ c v) := by
    intro c v ⟨h1, h2⟩
    rw [isMatched_mfOfIdx_iff] at h2
    have ⟨q, hq, hv'⟩ := h2
    dsimp only [type3_coreOk] at hcoreB
    have hok := allT.mp (allT.mp hcoreB c (memFins c)) q hq
    have hstep : ∀ a : Ix 11,
        ((7 ≤ a.1 && a.1 < 7 + k) ||
          match c.1 with | 0 => a.1 < 6 && a.1 != 3 | 1 => a.1 < 6 && a.1 != 5
                         | 2 => a.1 < 6 && a.1 != 2 | _ => o2 || (a.1 < 6 && a.1 != 0)) = true →
        isMatched (mkCore o2) c (mkV a) → False := by
      intro a ha hm
      by_cases ha7 : 7 ≤ a.1 ∧ a.1 < 7 + k
      · exact hcore_notZ o2 c _ hm.choose_spec.1 (mkV a) hm.choose_spec.2 (vZ a ha7.1 ha7.2)
      · have hnot7 : (7 ≤ a.1 && a.1 < 7 + k) = false := by
          cases h : (7 ≤ a.1 && a.1 < 7 + k); rfl
          exfalso; apply ha7; simpa only [andT, decide_eq_true_eq] using h
        rw [hnot7, falseOr] at ha
        by_cases hspec : c = 3 ∧ o2 = true
        · rcases hspec with ⟨rfl, rfl⟩; exact hcore_m3_empty (mkV a) hm
        · have ha6 : a.1 < 6 := by
            rcases c with ⟨cv, hcv⟩
            match cv with
            | 0 => simp only [andT, decide_eq_true_eq] at ha; exact ha.1
            | 1 => simp only [andT, decide_eq_true_eq] at ha; exact ha.1
            | 2 => simp only [andT, decide_eq_true_eq] at ha; exact ha.1
            | 3 =>
              have ho : o2 = false := by cases o2; rfl; exact (hspec ⟨rfl, rfl⟩).elim
              rw [ho, falseOr] at ha; simp only [andT, decide_eq_true_eq] at ha; exact ha.1
            | _ + 4 => omega
          rw [lt₆ a ha6] at hm
          apply hcore_free_p o2 c ⟨a.1, ha6⟩ _ hm
          rcases c with ⟨cv, hcv⟩
          match cv with
          | 0 => simp only [andT] at ha; exact ha.2
          | 1 => simp only [andT] at ha; exact ha.2
          | 2 => simp only [andT] at ha; exact ha.2
          | 3 =>
            have ho : o2 = false := by cases o2; rfl; exact (hspec ⟨rfl, rfl⟩).elim
            rw [ho, falseOr] at ha; simp only [andT] at ha; exact ha.2
          | _ + 4 => omega
    simp only [andT] at hok
    rcases hv' with rfl | rfl
    · exact hstep q.1 hok.1 h1
    · exact hstep q.2 hok.2 h1
  have eD : ∀ c₁ c₂, Dj ((mkCore o2).M c₁) (FZ.M c₂) := by
    intro c₁ c₂; rw [dL]; intro e h1 h2
    have ⟨x, hx, hxZ⟩ := hhit c₂ e h2
    exact hcore_notZ o2 c₁ e h1 x hx hxZ
  refine ⟨unionMF (mkCore o2) FZ vD eD, cS _ ?_ ?_⟩
  · intro v hv c
    rw [isMatched_unionMF_iff]; right
    obtain ⟨r, hr, rfl⟩ := hZsub v hv
    dsimp only [type3_covZ] at hcovZ
    have h1 := allT.mp hcovZ r (memFins r)
    simp only [hr, decide_true, Bool.not_true, falseOr] at h1
    have h2 := allT.mp h1 c (memFins c)
    have ⟨q, hq, hqr⟩ := anyT.mp h2
    rw [isMatched_mfOfIdx_iff]
    refine ⟨q, hq, ?_⟩
    simp only [orT, beq_iff_eq] at hqr
    have hz_eq : ∀ a : Ix 11, a.1 = 7 + r.1 → zs r = mkV a := λ a ha ↦ by
      rw [hmkV_ge7 a (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    rcases hqr with hq1 | hq2
    · exact Or.inl (hz_eq q.1 hq1)
    · exact Or.inr (hz_eq q.2 hq2)
  · intro i x hx
    rw [cov_unionMF]
    cases ho : o2
    · have := hcore_cov false i x hx (Or.inl rfl); omega
    · by_cases hi2 : i = 2
      · subst hi2
        have ht2eq : mkV 6 = x := by rw [hmkV_6]; exact ht2_eq x hx
        have hm : isMatched FZ 3 x := ht2eq ▸ isMatched_mfOfIdx_of_any 3 6 (hextra ho)
        have := cov_ge_of_isMatched_one 3 hm; omega
      · have := hcore_cov true i x hx (Or.inr hi2); omega

private lemma type3_mkCore_exists {n : ℕ} (B : B4 n)
    (p01 p02 p03 p12 p13 p23 : Ix n)
    (C : Vs n) (A : B4 n) (Z : Vs n)
    (xo : Ix 4 → Option (Ix n))
    (cE : C = {p01, p02, p03, p12, p13, p23})
    (hA_eq : ∀ i, A i = B i \ C)
    (hmem01 : p01 ∈ B 0 ∧ p01 ∈ B 1) (hmem03 : p03 ∈ B 0 ∧ p03 ∈ B 3)
    (hmem12 : p12 ∈ B 1 ∧ p12 ∈ B 2) (hmem23 : p23 ∈ B 2 ∧ p23 ∈ B 3)
    (hp01_n2 : p01 ∉ B 2) (hp01_n3 : p01 ∉ B 3)
    (hp03_n1 : p03 ∉ B 1) (hp03_n2 : p03 ∉ B 2)
    (hp12_n0 : p12 ∉ B 0) (hp12_n3 : p12 ∉ B 3)
    (hp23_n0 : p23 ∉ B 0) (hp23_n1 : p23 ∉ B 1)
    (hiB : ∀ i : Ix 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Ix 4, j ≠ i → x ∉ B j)
    (xS : ∀ i x, xo i = some x → x ∈ A i ∧ #(B i) = 4)
    (hZB : ∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i)
    (nHA : ∀ i : Ix 4, ∀ u ∈ A i, ∀ w : Ix n, w ∉ B i →
      ∀ X ∈ Ω.image B, ¬ (u ∈ X ∧ w ∈ X)) :
    ∃ mkCore : Bool → MatchFamily (Ω.image B) B,
      (∀ o2 c, ∀ e ∈ (mkCore o2).M c, ∀ v ∈ e, v ∉ Z) ∧
      (∀ o2 (i : Ix 4) x, xo i = some x → (o2 = false ∨ i ≠ 2) → 1 ≤ cov (mkCore o2) x) ∧
      (∀ o2 c v, v ∈ C →
        (c = 0 → v ≠ p12) → (c = 1 → v ≠ p23) → (c = 2 → v ≠ p03) → (c = 3 → v ≠ p01) →
        ¬ isMatched (mkCore o2) c v) ∧
      (∀ v, ¬ isMatched (mkCore true) 3 v) := by
  let ℋ := Ω.image B
  let mkCoreL (o2 : Bool) (c : Ix 4) : List (Ix n × Ix n) :=
    match c.1 with
    | 0 => match xo 3 with | some x => [(x, p12)] | none => []
    | 1 => match xo 0 with | some x => [(x, p23)] | none => []
    | 2 => match xo 1 with | some x => [(x, p03)] | none => []
    | _ => if o2 then [] else match xo 2 with | some x => [(x, p01)] | none => []
  have nC : ∀ i x, xo i = some x → x ∉ C := λ i x h ↦ by
    have h1 := (xS i x h).1; rw [hA_eq] at h1; exact (md.mp h1).2
  let mkCore (o2 : Bool) : MatchFamily ℋ B :=
    mfOfPairs ℋ B (mkCoreL o2)
      (by
        intro c p hp
        fin_cases c <;> dsimp only [mkCoreL] at hp
        · cases h : xo 3 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; intro eQ; dsimp only at eQ; exact nC 3 x h (by simp [cE, eQ])
        · cases h : xo 0 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; intro eQ; dsimp only at eQ; exact nC 0 x h (by simp [cE, eQ])
        · cases h : xo 1 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; intro eQ; dsimp only at eQ; exact nC 1 x h (by simp [cE, eQ])
        · split_ifs at hp
          · simp at hp
          · cases h : xo 2 with
            | none => simp [h] at hp
            | some x => simp [h] at hp; subst hp; intro eQ; dsimp only at eQ; exact nC 2 x h (by simp [cE, eQ]))
      (by
        intro c p hp X hX
        fin_cases c <;> dsimp only [mkCoreL] at hp
        · cases h : xo 3 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact nHA 3 x (xS 3 x h).1 p12 hp12_n3 X hX
        · cases h : xo 0 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact nHA 0 x (xS 0 x h).1 p23 hp23_n0 X hX
        · cases h : xo 1 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact nHA 1 x (xS 1 x h).1 p03 hp03_n1 X hX
        · split_ifs at hp
          · simp at hp
          · cases h : xo 2 with
            | none => simp [h] at hp
            | some x => simp [h] at hp; subst hp; exact nHA 2 x (xS 2 x h).1 p01 hp01_n2 X hX)
      (by
        intro c p hp
        fin_cases c <;> dsimp only [mkCoreL] at hp
        · cases h : xo 3 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact ⟨(hiB 3 x (xS 3 x h).1).2 0 (by decide), hp12_n0⟩
        · cases h : xo 0 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact ⟨(hiB 0 x (xS 0 x h).1).2 1 (by decide), hp23_n1⟩
        · cases h : xo 1 with
          | none => simp [h] at hp
          | some x => simp [h] at hp; subst hp; exact ⟨(hiB 1 x (xS 1 x h).1).2 2 (by decide), hp03_n2⟩
        · split_ifs at hp
          · simp at hp
          · cases h : xo 2 with
            | none => simp [h] at hp
            | some x => simp [h] at hp; subst hp; exact ⟨(hiB 2 x (xS 2 x h).1).2 3 (by decide), hp01_n3⟩)
      (by
        intro c p hp q hq hne
        fin_cases c <;> dsimp only [mkCoreL] at hp hq
        · cases h : xo 3 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim
        · cases h : xo 0 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim
        · cases h : xo 1 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim
        · split_ifs at hp hq
          · simp at hp
          · cases h : xo 2 with | none => simp [h] at hp | some x => simp [h] at hp hq; subst hp; subst hq; exact (hne rfl).elim)
      (by
        intro c₁ c₂ hne p hp q hq heq
        let prev : Ix 4 → Ix 4 := ![3, 0, 1, 2]
        have hprev_inj : Inj prev := by intro a b hab; fin_cases a <;> fin_cases b <;> simp [prev] at hab ⊢
        have hL_info : ∀ c r, r ∈ mkCoreL o2 c → r.1 ∈ A (prev c) ∧ r.2 ∈ C := by
          intro c r hr
          fin_cases c <;> dsimp only [mkCoreL] at hr
          · cases h : xo 3 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(xS 3 x h).1, by simp [cE]⟩
          · cases h : xo 0 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(xS 0 x h).1, by simp [cE]⟩
          · cases h : xo 1 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(xS 1 x h).1, by simp [cE]⟩
          · split_ifs at hr
            · simp at hr
            · cases h : xo 2 with | none => simp [h] at hr | some x => simp [h] at hr; subst hr; exact ⟨(xS 2 x h).1, by simp [cE]⟩
        have ⟨hp1, hp2⟩ := hL_info c₁ p hp
        have ⟨hq1, hq2⟩ := hL_info c₂ q hq
        rw [pair_ne_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hiB (prev c₁) p.1 hp1).2 (prev c₂) (λ h ↦ hne (hprev_inj h.symm)) (h1 ▸ (hiB (prev c₂) q.1 hq1).1)
        · rw [hA_eq] at hp1; exact (md.mp hp1).2 (h1 ▸ hq2))
  refine ⟨mkCore, ?_, ?_, ?_, ?_⟩
  · intro o2 c e he v hv hvZ
    dsimp only [mkCore, mfOfPairs] at he
    obtain ⟨p, hp, rfl⟩ := mi.mp he
    have hp' := mSet.mp hp
    simp only [mI, m1] at hv
    fin_cases c <;> dsimp only [mkCoreL] at hp'
    · cases h : xo 3 with
      | none => simp [h] at hp'
      | some x =>
        simp [h] at hp'; subst hp'
        rcases hv with hv | hv
        · exact hZB v hvZ 3 (hv ▸ (hiB 3 x (xS 3 x h).1).1)
        · exact hZB v hvZ 1 (hv ▸ hmem12.1)
    · cases h : xo 0 with
      | none => simp [h] at hp'
      | some x =>
        simp [h] at hp'; subst hp'
        rcases hv with hv | hv
        · exact hZB v hvZ 0 (hv ▸ (hiB 0 x (xS 0 x h).1).1)
        · exact hZB v hvZ 2 (hv ▸ hmem23.1)
    · cases h : xo 1 with
      | none => simp [h] at hp'
      | some x =>
        simp [h] at hp'; subst hp'
        rcases hv with hv | hv
        · exact hZB v hvZ 1 (hv ▸ (hiB 1 x (xS 1 x h).1).1)
        · exact hZB v hvZ 0 (hv ▸ hmem03.1)
    · split_ifs at hp'
      · simp at hp'
      · cases h : xo 2 with
        | none => simp [h] at hp'
        | some x =>
          simp [h] at hp'; subst hp'
          rcases hv with hv | hv
          · exact hZB v hvZ 2 (hv ▸ (hiB 2 x (xS 2 x h).1).1)
          · exact hZB v hvZ 0 (hv ▸ hmem01.1)
  · intro o2 i x hx hok
    fin_cases i
    · change xo 0 = some x at hx
      apply cov_ge_of_isMatched_one 1
      dsimp only [mkCore]; rw [matched_pairs]
      exact ⟨(x, p23), by dsimp only [mkCoreL, Fin.val_one]; simp [hx], Or.inl rfl⟩
    · change xo 1 = some x at hx
      apply cov_ge_of_isMatched_one 2
      dsimp only [mkCore]; rw [matched_pairs]
      exact ⟨(x, p03), by dsimp only [mkCoreL, Fin.val_two]; simp [hx], Or.inl rfl⟩
    · change xo 2 = some x at hx
      have hfalse : o2 = false := hok.resolve_right (λ h ↦ h rfl)
      apply cov_ge_of_isMatched_one 3
      dsimp only [mkCore]; rw [matched_pairs]
      exact ⟨(x, p01), by dsimp only [mkCoreL]; rw [if_neg (by simp [hfalse])]; simp [hx], Or.inl rfl⟩
    · change xo 3 = some x at hx
      apply cov_ge_of_isMatched_one 0
      dsimp only [mkCore]; rw [matched_pairs]
      exact ⟨(x, p12), by dsimp only [mkCoreL, Fin.val_zero]; simp [hx], Or.inl rfl⟩
  · intro o2 c v hvC h0 h1 h2 h3 hm
    dsimp only [mkCore] at hm; rw [matched_pairs] at hm
    have ⟨p, hp, hv⟩ := hm
    fin_cases c <;> dsimp only [mkCoreL] at hp
    · cases h : xo 3 with
      | none => simp [h] at hp
      | some x =>
        simp [h] at hp; subst hp
        rcases hv with hv | hv
        · dsimp only at hv; exact nC 3 x h (hv ▸ hvC)
        · exact h0 rfl hv
    · cases h : xo 0 with
      | none => simp [h] at hp
      | some x =>
        simp [h] at hp; subst hp
        rcases hv with hv | hv
        · dsimp only at hv; exact nC 0 x h (hv ▸ hvC)
        · exact h1 rfl hv
    · cases h : xo 1 with
      | none => simp [h] at hp
      | some x =>
        simp [h] at hp; subst hp
        rcases hv with hv | hv
        · dsimp only at hv; exact nC 1 x h (hv ▸ hvC)
        · exact h2 rfl hv
    · split_ifs at hp
      · simp at hp
      · cases h : xo 2 with
        | none => simp [h] at hp
        | some x =>
          simp [h] at hp; subst hp
          rcases hv with hv | hv
          · dsimp only at hv; exact nC 2 x h (hv ▸ hvC)
          · exact h3 rfl hv
  · intro v hm; dsimp only [mkCore] at hm; rw [matched_pairs] at hm; dsimp only [mkCoreL] at hm; simp at hm

set_option maxHeartbeats 600000 in
/-- **Type III (`K_4` with 6 distinct pairwise intersections, `m = 4`)**:
`B 0 ∩ B 1 = {p01}`, ..., `B 2 ∩ B 3 = {p23}`, all 6 distinct. -/
lemma solve_K4_type3 {n : ℕ} (B : B4 n)
    (injB : Inj B)
    (hB3 : Large B)
    (lin : Thin B)
    (p01 p02 p03 p12 p13 p23 : Ix n)
    (hp01 : p01 ∈ B 0 ∩ B 1) (hp02 : p02 ∈ B 0 ∩ B 2) (hp03 : p03 ∈ B 0 ∩ B 3)
    (hp12 : p12 ∈ B 1 ∩ B 2) (hp13 : p13 ∈ B 1 ∩ B 3) (hp23 : p23 ∈ B 2 ∩ B 3)
    (hno3 : ∀ v : Ix n, ¬ (∃ i j k : Ix 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v ∈ B i ∧ v ∈ B j ∧ v ∈ B k)) :
    ∃ F : MatchFamily (Ω.image B) B,
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ((Ω.image B).filter (λ X ↦ v ∈ X)), (#X - 1)) + cov F v := by
  let ℋ := Ω.image B
  -- All 6 intersection points are pairwise distinct and do not belong to the other 2 blocks!
  have hmem01 := mb.mp hp01
  have hmem02 := mb.mp hp02
  have hmem03 := mb.mp hp03
  have hmem12 := mb.mp hp12
  have hmem13 := mb.mp hp13
  have hmem23 := mb.mp hp23
  have hN : ∀ {i j k : Ix 4} {v : Ix n}, v ∈ B i ∩ B j → i ≠ j ∧ i ≠ k ∧ j ≠ k → v ∉ B k := by
    rintro i j k v h ⟨a,b,c⟩ hk
    exact hno3 v ⟨i,j,k,a,b,c,(mb.mp h).1,(mb.mp h).2,hk⟩
  have hp01_n2 : p01 ∉ B 2 := hN hp01 (by decide)
  have hp01_n3 : p01 ∉ B 3 := hN hp01 (by decide)
  have hp02_n1 : p02 ∉ B 1 := hN hp02 (by decide)
  have hp02_n3 : p02 ∉ B 3 := hN hp02 (by decide)
  have hp03_n1 : p03 ∉ B 1 := hN hp03 (by decide)
  have hp03_n2 : p03 ∉ B 2 := hN hp03 (by decide)
  have hp12_n0 : p12 ∉ B 0 := hN hp12 (by decide)
  have hp12_n3 : p12 ∉ B 3 := hN hp12 (by decide)
  have hp13_n0 : p13 ∉ B 0 := hN hp13 (by decide)
  have hp13_n2 : p13 ∉ B 2 := hN hp13 (by decide)
  have hp23_n0 : p23 ∉ B 0 := hN hp23 (by decide)
  have hp23_n1 : p23 ∉ B 1 := hN hp23 (by decide)
  have ⟨d01_02, d01_03, d01_12, d01_13, d01_23, d02_03, d02_12, d02_13, d02_23, d03_12, d03_13, d03_23, d12_13, d12_23, d13_23⟩ :
    p01 ≠ p02 ∧ p01 ≠ p03 ∧ p01 ≠ p12 ∧ p01 ≠ p13 ∧ p01 ≠ p23 ∧
    p02 ≠ p03 ∧ p02 ≠ p12 ∧ p02 ≠ p13 ∧ p02 ≠ p23 ∧ p03 ≠ p12 ∧
    p03 ≠ p13 ∧ p03 ≠ p23 ∧ p12 ≠ p13 ∧ p12 ≠ p23 ∧ p13 ≠ p23 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  -- Define C and A i = B i \ C
  let C : Vs n := {p01, p02, p03, p12, p13, p23}
  let A : B4 n := λ i ↦ B i \ C
  have hiB : ∀ i : Ix 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Ix 4, j ≠ i → x ∉ B j := by
    intro i x hx
    have ⟨hxBi, hxC⟩ := md.mp hx
    refine ⟨hxBi, λ j hji hxBj ↦ hxC ?_⟩
    have meet : ∀ i j : Ix 4, i ≠ j → ∃ p ∈ C, p ∈ B i ∩ B j := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [C, mb] <;> grind
    have ⟨p,hp,hq⟩ := meet j i hji
    exact (leOne.mp (lin j i hji) p hq x (mb.mpr ⟨hxBj,hxBi⟩)) ▸ hp
  have hAi_card : ∀ i : Ix 4, #(A i) + 3 = #(B i) := by
    intro i
    have hL : B i ∩ C = match i with
        | 0 => {p01, p02, p03}
        | 1 => {p01, p12, p13}
        | 2 => {p02, p12, p23}
        | 3 => {p03, p13, p23} := by
      fin_cases i <;> ext x <;> simp only [mb, C, mI, m1]
      all_goals grind
    have hcard_inter : (B i ∩ C).card = 3 := by
      rw [hL]
      fin_cases i
      · rw [insC (by simp [d01_02, d01_03]), card_pair d02_03]
      · rw [insC (by simp [d01_12, d01_13]), card_pair d12_13]
      · rw [insC (by simp [d02_12, d02_23]), card_pair d12_23]
      · rw [insC (by simp [d03_13, d03_23]), card_pair d13_23]
    have h := partC (B i) C
    dsimp only [A]; omega
  -- Optional unique element `x i` when `(B i).card = 4` (i.e. `(A i).card = 1`)
  let hasX (i : Ix 4) : Prop := #(B i) = 4
  let xo (i : Ix 4) : Option (Ix n) :=
    if h : hasX i then some (posC.mp (by have := hAi_card i; dsimp only [hasX] at h; omega : 0 < #(A i))).choose else none
  have xS : ∀ i x, xo i = some x → x ∈ A i ∧ #(B i) = 4 := by
    intro i x hx
    dsimp only [xo] at hx
    split_ifs at hx with h
    injection hx with hxeq; subst hxeq
    exact ⟨(posC.mp (by have := hAi_card i; dsimp only [hasX] at h; omega : 0 < #(A i))).choose_spec, h⟩
  have hxOpt_unique : ∀ i x, #(B i) = 4 → x ∈ A i → xo i = some x := by
    intro i x h4 hx
    have h1 : #(A i) = 1 := by have := hAi_card i; omega
    dsimp only [xo]; rw [dif_pos h4]
    congr 1
    exact leOne.mp (by omega) _ (posC.mp (by omega)).choose_spec _ hx
  -- Helper: any v ∈ A i with xOpt i = some v is not in C, not in any B j (j ≠ i), and distinct from A j (j ≠ i)
  let Z : Vs n := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  have hZB : ∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i := by
    intro v hv i
    have h := (md.mp hv).2
    simp only [mOr, not_or] at h
    fin_cases i
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hnot_in_H_of_Z : ∀ z ∈ Z, ∀ w : Ix n, ∀ X ∈ ℋ, ¬ (z ∈ X ∧ w ∈ X) := by
    intro z hz w X hX ⟨hzX, _⟩
    obtain ⟨i, _, rfl⟩ := mi.mp hX
    exact hZB z hz i hzX
  have nHA : ∀ i : Ix 4, ∀ u ∈ A i, ∀ w : Ix n, w ∉ B i → ∀ X ∈ ℋ, ¬ (u ∈ X ∧ w ∈ X) := by
    intro i u hu w hwBi X hX ⟨huX, hwX⟩
    obtain ⟨j, _, rfl⟩ := mi.mp hX
    by_cases hji : j = i
    · subst hji; exact hwBi hwX
    · exact (hiB i u hu).2 j hji huX
  -- Coverage sufficiency lemma for Type III: only need Z covered 4 times, and each xOpt i = some x covered 1 time!
  have cS : ∀ F : MatchFamily ℋ B,
      (∀ v ∈ Z, ∀ c : Ix 4, isMatched F c v) →
      (∀ i : Ix 4, ∀ x, xo i = some x → 1 ≤ cov F x) →
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1)) + cov F v := by
    intro F hFZ hFX v
    rw [sum_deg_four B injB v]
    by_cases hvZ : v ∈ Z
    · have hc := cov_eq_m_of_forall (hFZ v hvZ); omega
    · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by
        by_contra h; exact hvZ (md.mpr ⟨iu _, h⟩)
      by_cases hvC : v ∈ C
      · -- Every vertex in C lies in two blocks, each of size ≥ 3, so sum ≥ 2 + 2 = 4!
        have h2 : ∃ i j : Ix 4, i ≠ j ∧ v ∈ B i ∧ v ∈ B j := by
          simp only [C, mI, m1] at hvC
          rcases hvC with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, 1, by decide, hmem01.1, hmem01.2⟩
          · exact ⟨0, 2, by decide, hmem02.1, hmem02.2⟩
          · exact ⟨0, 3, by decide, hmem03.1, hmem03.2⟩
          · exact ⟨1, 2, by decide, hmem12.1, hmem12.2⟩
          · exact ⟨1, 3, by decide, hmem13.1, hmem13.2⟩
          · exact ⟨2, 3, by decide, hmem23.1, hmem23.2⟩
        have ⟨i, j, hij, hvi, hvj⟩ := h2
        have hL : ({i, j} : Finset (Ix 4)) ⊆ Ω := subset_univ _
        have hsum := sum_le_sum_of_subset (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0) hL
        rw [sum_pair hij, if_pos hvi, if_pos hvj] at hsum
        have hi3 := hB3 i; have hj3 := hB3 j
        omega
      · -- v ∈ A i for some i!
        have hex : ∃ i : Ix 4, v ∈ A i := by
          simp only [mOr] at hvU
          rcases hvU with ((h | h) | h) | h
          · exact ⟨0, md.mpr ⟨h, hvC⟩⟩
          · exact ⟨1, md.mpr ⟨h, hvC⟩⟩
          · exact ⟨2, md.mpr ⟨h, hvC⟩⟩
          · exact ⟨3, md.mpr ⟨h, hvC⟩⟩
        have ⟨i, hvi⟩ := hex
        have hvBi : v ∈ B i := (hiB i v hvi).1
        have hsingle : #(B i) - 1 ≤ ∑ k : Ix 4, if v ∈ B k then #(B k) - 1 else 0 := by
          have := single_le_sum (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0)
            (λ _ _ ↦ Nat.zero_le _) (iu i)
          rwa [if_pos hvBi] at this
        have hAi_pos : 1 ≤ #(A i) := posC.mpr ⟨v, hvi⟩
        have hBi4 : 4 ≤ #(B i) := by have := hAi_card i; omega
        by_cases h5 : 5 ≤ #(B i)
        · omega
        · have heq4 : #(B i) = 4 := by omega
          have hcv := hFX i v (hxOpt_unique i v heq4 hvi)
          omega
  obtain ⟨mkCore, hcore_notZ, hcore_cov, hcore_free, hcore_m3_empty⟩ :=
    type3_mkCore_exists B p01 p02 p03 p12 p13 p23 C A Z xo rfl (λ _ ↦ rfl)
      hmem01 hmem03 hmem12 hmem23 hp01_n2 hp01_n3 hp03_n1 hp03_n2 hp12_n0 hp12_n3 hp23_n0 hp23_n1
      hiB xS hZB nHA
  -- Now split by Z.card: 0, 1, 2, 3, 4, or ≥ 5!
  by_cases hz0 : #Z = 0
  · refine ⟨mkCore false, cS _ ?_ (λ i x hx ↦ hcore_cov false i x hx (Or.inl rfl))⟩
    intro v hv; have := posC.mpr ⟨v, hv⟩; omega
  -- Uniform indexed FZ combiner for z ∈ {1, 2, 3, 4}!
  obtain ⟨t2, ht2_n3, ht2_notZ, ht2_ne_C, ht2_eq⟩ : ∃ t2 : Ix n,
      t2 ∉ B 3 ∧ t2 ∉ Z ∧
      (∀ q ∈ ({p02, p03, p12, p13, p23} : Vs n), t2 ≠ q) ∧
      (∀ x, xo 2 = some x → t2 = x) := by
    refine ⟨(xo 2).getD p01, ?_, ?_, ?_, λ x hx ↦ by simp [hx]⟩
    · cases h : xo 2 with
      | none => exact hp01_n3
      | some x => exact (hiB 2 x (xS 2 x h).1).2 3 (by decide)
    · cases h : xo 2 with
      | none => exact λ hZ ↦ hZB p01 hZ 0 hmem01.1
      | some x => exact λ hZ ↦ hZB x hZ 2 (hiB 2 x (xS 2 x h).1).1
    · intro q hq
      cases h : xo 2 with
      | none =>
        simp only [mI, m1] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact d01_02
        · exact d01_03
        · exact d01_12
        · exact d01_13
        · exact d01_23
      | some x =>
        intro eQ; subst eQ
        have hqC : x ∈ C := by
          simp only [mI, m1] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [C]
        exact (md.mp (xS 2 x h).1).2 hqC
  let pVec (a : Ix 6) : Ix n :=
    match a.1 with | 0 => p01 | 1 => p02 | 2 => p03 | 3 => p12 | 4 => p13 | _ => p23
  have hp_inj : Inj pVec := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [pVec] at h; grind)
  have hp_notZ : ∀ a : Ix 6, pVec a ∉ Z := by
    rintro ⟨av, hav⟩ hZ; dsimp only [pVec] at hZ
    match av with
    | 0 => exact hZB _ hZ 0 hmem01.1 | 1 => exact hZB _ hZ 0 hmem02.1
    | 2 => exact hZB _ hZ 0 hmem03.1 | 3 => exact hZB _ hZ 1 hmem12.1
    | 4 => exact hZB _ hZ 1 hmem13.1 | 5 => exact hZB _ hZ 2 hmem23.1
    | _ + 6 => omega
  have hp_av : ∀ (c : Ix 4) (a : Ix 6),
      (match a.1 with | 0 => c == 2 || c == 3 | 1 => c == 1 || c == 3 | 2 => c == 1 || c == 2
                      | 3 => c == 0 || c == 3 | 4 => c == 0 || c == 2 | _ => c == 0 || c == 1) = true →
      pVec a ∉ B c := by
    intro c a h
    fin_cases a <;> fin_cases c <;> dsimp only [pVec] at h ⊢ <;>
      first
      | exact absurd h (by decide)
      | assumption
  have ht2_ne_p : ∀ a : Ix 6, a.1 ≠ 0 → t2 ≠ pVec a := by
    rintro ⟨av, hav⟩ h0; dsimp only [pVec] at h0 ⊢
    match av with
    | 0 => exact (h0 rfl).elim
    | 1 => exact ht2_ne_C p02 (by simp) | 2 => exact ht2_ne_C p03 (by simp)
    | 3 => exact ht2_ne_C p12 (by simp) | 4 => exact ht2_ne_C p13 (by simp)
    | 5 => exact ht2_ne_C p23 (by simp) | _ + 6 => omega
  have hcore_free_p : ∀ o2 (c : Ix 4) (a : Ix 6),
      (match c.1 with | 0 => a.1 != 3 | 1 => a.1 != 5 | 2 => a.1 != 2 | _ => a.1 != 0) = true →
      ¬ isMatched (mkCore o2) c (pVec a) := by
    intro o2 c a hok
    have hpC : pVec a ∈ C := by
      rcases a with ⟨av, hav⟩; dsimp only [pVec]
      match av with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [C]
      | _ + 6 => omega
    have hne : ∀ (b : Ix 6), a.1 ≠ b.1 → pVec a ≠ pVec b := λ b hab ↦
      hp_inj.ne (λ h ↦ hab (congrArg Fin.val h))
    apply hcore_free o2 c (pVec a) hpC
    · intro hc; subst hc; exact hne 3 (by simpa using hok)
    · intro hc; subst hc; exact hne 5 (by simpa using hok)
    · intro hc; subst hc; exact hne 2 (by simpa using hok)
    · intro hc; subst hc; exact hne 0 (by simpa using hok)
  have hbuild_idx := type3_build_idx B Z pVec t2 mkCore xo hZB hp_inj hp_notZ hp_av
    ht2_n3 ht2_notZ ht2_ne_p ht2_eq hcore_notZ hcore_cov hcore_free_p hcore_m3_empty cS
  by_cases hz1 : #Z = 1
  · have ⟨z0, zE⟩ := card_eq_one.mp hz1
    have z0m : z0 ∈ Z := by rw [zE]; simp
    exact hbuild_idx false 1 ![z0, p01, p01, p01]
      (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> omega)
      (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only at hr hs <;> omega)
      (λ v hv ↦ by rw [zE, m1] at hv; exact ⟨0, by omega, hv⟩)
      type3_Tz1 chk_t3_z1.1 chk_t3_z1.2.1 chk_t3_z1.2.2.1 chk_t3_z1.2.2.2 (by intro h; cases h)
  by_cases hz2 : #Z = 2
  · have ⟨z0, z1, hz01, zE⟩ := card_eq_two.mp hz2
    have z0m : z0 ∈ Z := by rw [zE]; simp
    have z1m : z1 ∈ Z := by rw [zE]; simp
    exact hbuild_idx false 2 ![z0, z1, p01, p01]
      (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> omega)
      (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr hs ⊢ <;> omega)
      (λ v hv ↦ by rw [zE] at hv; simp only [mI, m1] at hv; rcases hv with rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩)
      type3_Tz2 chk_t3_z2.1 chk_t3_z2.2.1 chk_t3_z2.2.2.1 chk_t3_z2.2.2.2 (by intro h; cases h)
  by_cases hz3 : #Z = 3
  · have ⟨z0, z1, z2, hz01, hz02, hz12, zE⟩ := exists_three_of_card_eq_three hz3
    have z0m : z0 ∈ Z := by rw [zE]; simp
    have z1m : z1 ∈ Z := by rw [zE]; simp
    have z2m : z2 ∈ Z := by rw [zE]; simp
    exact hbuild_idx true 3 ![z0, z1, z2, p01]
      (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> first | omega | exact z0m | exact z1m | exact z2m)
      (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr hs ⊢ <;> first | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz12 | exact hz12.symm)
      (λ v hv ↦ by rw [zE] at hv; simp only [mI, m1] at hv; rcases hv with rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩)
      type3_Tz3 chk_t3_z3.1 chk_t3_z3.2.1 chk_t3_z3.2.2.1 chk_t3_z3.2.2.2 (λ _ ↦ chk_t3_z3_t2)
  by_cases hz4 : #Z = 4
  · have ⟨z0, z1, z2, z3, hz01, hz02, hz03, hz12, hz13, hz23, zE⟩ := exists_four_of_card_eq_four hz4
    have z0m : z0 ∈ Z := by rw [zE]; simp
    have z1m : z1 ∈ Z := by rw [zE]; simp
    have z2m : z2 ∈ Z := by rw [zE]; simp
    have hz3Z : z3 ∈ Z := by rw [zE]; simp
    exact hbuild_idx false 4 ![z0, z1, z2, z3]
      (λ r _ ↦ by fin_cases r; exact z0m; exact z1m; exact z2m; exact hz3Z)
      (λ r s _ _ hrs ↦ by fin_cases r <;> fin_cases s <;> simp only <;> first
        | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz03 | exact hz03.symm
        | exact hz12 | exact hz12.symm | exact hz13 | exact hz13.symm | exact hz23 | exact hz23.symm)
      (λ v hv ↦ by rw [zE] at hv; simp only [mI, m1] at hv; rcases hv with rfl | rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩)
      type3_Tz4 chk_t3_z4.1 chk_t3_z4.2.1 chk_t3_z4.2.2.1 chk_t3_z4.2.2.2 (by intro h; cases h)
  · -- z ≥ 5: use circleZFamily with w = ![p13, p02, p01, p02]!
    have hbig : (#Z % 2 = 1 ∧ 4 ≤ #Z) ∨ (#Z % 2 = 0 ∧ 5 ≤ #Z) := by omega
    let wZ (c : Ix 4) : Ix n := match c.1 with | 0 => p13 | 1 => p02 | 2 => p01 | _ => p02
    have ⟨FZ, hFZ_cov, hFZ_out, hFZ_hitZ⟩ := circleZFamily ℋ B Z
      (λ X hX ↦ by
        obtain ⟨i, _, rfl⟩ := mi.mp hX
        exact dL.mpr λ v hv ↦ hZB v hv i)
      (λ c ↦ dL.mpr λ v hv ↦ hZB v hv c)
      wZ
      (λ c hmem ↦ by
        fin_cases c <;> dsimp only [wZ] at hmem
        · exact hZB p13 hmem 1 hmem13.1
        · exact hZB p02 hmem 0 hmem02.1
        · exact hZB p01 hmem 0 hmem01.1
        · exact hZB p02 hmem 0 hmem02.1)
      (λ c ↦ by fin_cases c <;> dsimp only [wZ] <;> assumption)
      hbig
    have vD : ∀ c v, ¬ (isMatched (mkCore false) c v ∧ isMatched FZ c v) := by
      intro c v ⟨h1, h2⟩
      have hvnotZ : v ∉ Z := hcore_notZ false c _ h1.choose_spec.1 v h1.choose_spec.2
      obtain ⟨_, rfl⟩ := hFZ_out c v hvnotZ h2
      fin_cases c <;> dsimp only [wZ] at h1
      · exact hcore_free false 0 p13 (by simp [C]) (λ _ ↦ d12_13.symm) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) h1
      · exact hcore_free false 1 p02 (by simp [C]) (by intro h; cases h) (λ _ ↦ d02_23) (by intro h; cases h) (by intro h; cases h) h1
      · exact hcore_free false 2 p01 (by simp [C]) (by intro h; cases h) (by intro h; cases h) (λ _ ↦ d01_03) (by intro h; cases h) h1
      · exact hcore_free false 3 p02 (by simp [C]) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (λ _ ↦ d01_02.symm) h1
    have eD : ∀ c₁ c₂, Dj ((mkCore false).M c₁) (FZ.M c₂) := by
      intro c₁ c₂; rw [dL]; intro e h1 h2
      have ⟨x, hx, hxZ⟩ := hFZ_hitZ c₂ e h2
      exact hcore_notZ false c₁ e h1 x hx hxZ
    refine ⟨unionMF (mkCore false) FZ vD eD, cS _ ?_ ?_⟩
    · intro v hv c; rw [isMatched_unionMF_iff]; exact Or.inr (hFZ_cov v hv c)
    · intro i x hx; rw [cov_unionMF]; have := hcore_cov false i x hx (Or.inl rfl); omega

end K4Cases

end E19H2Proof

namespace E19H2Proof

open Finset
open scoped Classical Finset
open _root_ renaming Disjoint → Dj

section K4Type2And1

private def idxHit10 (T : Ix 4 → List (Ix 10 × Ix 10)) (c : Ix 4) (a : Ix 10) : Bool :=
  (T c).any (λ q ↦ (q.1 == a) || (q.2 == a))

private def type2Z_ne (k : ℕ) (a b : Ix 10) : Bool :=
  (a.1 < 6 + k && b.1 < 6 + k) && (a != b)

private def type2Z_good (k : ℕ) (a b : Ix 10) : Bool :=
  (a.1 < 6 + k && b.1 < 6 + k) && (6 ≤ a.1 || 6 ≤ b.1)

private def type2Z_avoids (k : ℕ) (c : Ix 4) (a : Ix 10) : Bool :=
  (a.1 < 6 + k) &&
  match a.1 with
  | 0 => c == 3
  | 1 => c == 1 || c == 2
  | 2 => c == 0 || c == 2
  | 3 => c == 0 || c == 1
  | 4 => c == 3
  | 5 => c == 3
  | _ => true

private def type2Z_T1 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(6, 2)], [(6, 3)], [(6, 1)], [(6, 0)] ]

private def type2Z_T2 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(6, 2), (7, 3)], [(6, 3), (7, 1)], [(6, 1), (7, 2)], [(6, 7)] ]

private def type2Z_T3 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(7, 8), (6, 2)], [(6, 8), (7, 3)], [(6, 7), (8, 1)], [(6, 0), (7, 4), (8, 5)] ]

private def type2Z_T4 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(6, 7), (8, 2), (9, 3)], [(8, 9), (6, 3), (7, 1)], [(6, 8), (7, 2), (9, 1)], [(7, 9), (6, 0), (8, 4)] ]

private def type2Z_covZ (k : ℕ) (T : Ix 4 → List (Ix 10 × Ix 10)) : Bool :=
  (fins 4).all (λ r ↦ !(r.1 < k) ||
    (fins 4).all (λ c ↦ (T c).any (λ q ↦ q.1.1 == 6 + r.1 || q.2.1 == 6 + r.1)))

private def type2Z_hitZ (k : ℕ) (T : Ix 4 → List (Ix 10 × Ix 10)) : Bool :=
  (fins 4).all (λ c ↦ (T c).all (λ q ↦ (6 ≤ q.1.1 && q.1.1 < 6 + k) || (6 ≤ q.2.1 && q.2.1 < 6 + k)))

private def type2Z_noA (T : Ix 4 → List (Ix 10 × Ix 10)) : Bool :=
  (fins 4).all (λ c ↦ (c == 3) || (T c).all (λ q ↦ (q.1.1 != 4 && q.1.1 != 5) && (q.2.1 != 4 && q.2.1 != 5)))

private def type2Z_m3Ok (k : ℕ) (T : Ix 4 → List (Ix 10 × Ix 10)) : Bool :=
  let ok (a : Ix 10) : Bool :=
    (6 ≤ a.1 && a.1 < 6 + k) || (a.1 == 0) || (k == 4 && a.1 == 4) || (k == 3 && (a.1 == 4 || a.1 == 5))
  (T 3).all (λ q ↦ ok q.1 && ok q.2)

private lemma chk_t2z_1 : checkIdxTable (type2Z_ne 1) (type2Z_good 1) (type2Z_avoids 1) type2Z_T1 = true ∧
    type2Z_covZ 1 type2Z_T1 = true ∧ type2Z_hitZ 1 type2Z_T1 = true ∧ type2Z_noA type2Z_T1 = true ∧ type2Z_m3Ok 1 type2Z_T1 = true := by decide

private lemma chk_t2z_2 : checkIdxTable (type2Z_ne 2) (type2Z_good 2) (type2Z_avoids 2) type2Z_T2 = true ∧
    type2Z_covZ 2 type2Z_T2 = true ∧ type2Z_hitZ 2 type2Z_T2 = true ∧ type2Z_noA type2Z_T2 = true ∧ type2Z_m3Ok 2 type2Z_T2 = true := by decide

private lemma chk_t2z_3 : checkIdxTable (type2Z_ne 3) (type2Z_good 3) (type2Z_avoids 3) type2Z_T3 = true ∧
    type2Z_covZ 3 type2Z_T3 = true ∧ type2Z_hitZ 3 type2Z_T3 = true ∧ type2Z_noA type2Z_T3 = true ∧ type2Z_m3Ok 3 type2Z_T3 = true := by decide

private lemma chk_t2z_4 : checkIdxTable (type2Z_ne 4) (type2Z_good 4) (type2Z_avoids 4) type2Z_T4 = true ∧
    type2Z_covZ 4 type2Z_T4 = true ∧ type2Z_hitZ 4 type2Z_T4 = true ∧ type2Z_noA type2Z_T4 = true ∧ type2Z_m3Ok 4 type2Z_T4 = true := by decide

private lemma chk_t2z_3_hits : idxHit10 type2Z_T3 3 4 = true ∧ idxHit10 type2Z_T3 3 5 = true := by decide
private lemma chk_t2z_4_hits : idxHit10 type2Z_T4 3 4 = true := by decide

private lemma type2_build_FZ {n : ℕ} (B : B4 n)
    (C : Vs n) (A : B4 n) (Z : Vs n)
    (v0 p0 p1 p2 u0 u1 : Ix n)
    (cE : C = {v0, p0, p1, p2})
    (hZB : ∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i)
    (hC_notZ : ∀ v ∈ C, v ∉ Z)
    (hAZ : ∀ i : Ix 4, ∀ u ∈ A i, u ∉ Z)
    (hA_notC : ∀ i : Ix 4, ∀ u ∈ A i, u ∉ C)
    (hu0 : u0 ∈ A 0) (hu1 : u1 ∈ A 1)
    (hiB : ∀ i : Ix 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Ix 4, j ≠ i → x ∉ B j)
    (hv0_n3 : v0 ∉ B 3) (hp0_n1 : p0 ∉ B 1) (hp0_n2 : p0 ∉ B 2)
    (hp1_n0 : p1 ∉ B 0) (hp1_n2 : p1 ∉ B 2) (hp2_n0 : p2 ∉ B 0) (hp2_n1 : p2 ∉ B 1)
    (dv0_p0 : v0 ≠ p0) (dv0_p1 : v0 ≠ p1) (dv0_p2 : v0 ≠ p2)
    (dp01 : p0 ≠ p1) (dp02 : p0 ≠ p2) (dp12 : p1 ≠ p2)
    (k : ℕ) (hk : #Z = k) (zs : Ix 4 → Ix n)
    (hzZ : ∀ r : Ix 4, r.1 < k → zs r ∈ Z)
    (hzne : ∀ r s : Ix 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s)
    (hZsub : ∀ v ∈ Z, ∃ r : Ix 4, r.1 < k ∧ v = zs r)
    (T : Ix 4 → List (Ix 10 × Ix 10))
    (hchk : checkIdxTable (type2Z_ne k) (type2Z_good k) (type2Z_avoids k) T = true)
    (hcovZ : type2Z_covZ k T = true)
    (hhitZ : type2Z_hitZ k T = true)
    (hnoA : type2Z_noA T = true)
    (hm3Ok : type2Z_m3Ok k T = true)
    (h3hit : k = 3 → idxHit10 T 3 4 = true ∧ idxHit10 T 3 5 = true)
    (h4hit : k = 4 → idxHit10 T 3 4 = true) :
    ∃ FZ : MatchFamily (Ω.image B) B,
      (∀ v ∈ Z, ∀ c : Ix 4, isMatched FZ c v) ∧
      (∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z) ∧
      (∀ i : Ix 4, ∀ u ∈ A i, ∀ c : Ix 4, c ≠ 3 → ¬ isMatched FZ c u) ∧
      (∀ u : Ix n, u ∉ Z → isMatched FZ 3 u →
        u = v0 ∨ (#Z = 4 ∧ u = u0) ∨ (#Z = 3 ∧ (u = u0 ∨ u = u1))) ∧
      (#Z = 3 → isMatched FZ 3 u0 ∧ isMatched FZ 3 u1) ∧
      (#Z = 4 → isMatched FZ 3 u0) := by
  let ℋ := Ω.image B
  let base6 (a : Ix 6) : Ix n :=
    match a.1 with | 0 => v0 | 1 => p0 | 2 => p1 | 3 => p2 | 4 => u0 | _ => u1
  have hbase6_notZ : ∀ a : Ix 6, base6 a ∉ Z := by
    rintro ⟨av, hav⟩; dsimp only [base6]
    match av with
    | 0 => exact hC_notZ v0 (by simp [cE]) | 1 => exact hC_notZ p0 (by simp [cE])
    | 2 => exact hC_notZ p1 (by simp [cE]) | 3 => exact hC_notZ p2 (by simp [cE])
    | 4 => exact hAZ 0 u0 hu0 | 5 => exact hAZ 1 u1 hu1
    | _ + 6 => omega
  have hbase6_inj : Inj base6 := by
    have du0C : ∀ q ∈ C, q ≠ u0 := λ q hq h ↦ hA_notC 0 u0 hu0 (h ▸ hq)
    have du1C : ∀ q ∈ C, q ≠ u1 := λ q hq h ↦ hA_notC 1 u1 hu1 (h ▸ hq)
    have du01 : u0 ≠ u1 := λ h ↦ (hiB 0 u0 hu0).2 1 (by decide) (h ▸ (hiB 1 u1 hu1).1)
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [base6] at hab <;>
      first
      | rfl
      | exact (dv0_p0 hab).elim | exact (dv0_p0 hab.symm).elim
      | exact (dv0_p1 hab).elim | exact (dv0_p1 hab.symm).elim
      | exact (dv0_p2 hab).elim | exact (dv0_p2 hab.symm).elim
      | exact (dp01 hab).elim | exact (dp01 hab.symm).elim
      | exact (dp02 hab).elim | exact (dp02 hab.symm).elim
      | exact (dp12 hab).elim | exact (dp12 hab.symm).elim
      | exact (du01 hab).elim | exact (du01 hab.symm).elim
      | exact (du0C _ (by simp [cE]) hab).elim | exact (du0C _ (by simp [cE]) hab.symm).elim
      | exact (du1C _ (by simp [cE]) hab).elim | exact (du1C _ (by simp [cE]) hab.symm).elim
  let mkV (a : Ix 10) : Ix n :=
    if h6 : a.1 < 6 then base6 ⟨a.1, h6⟩ else zs ⟨a.1 - 6, by omega⟩
  have lt₆ : ∀ a : Ix 10, (h : a.1 < 6) → mkV a = base6 ⟨a.1, h⟩ := λ a h ↦ by dsimp only [mkV]; exact dif_pos h
  have hmkV_ge6 : ∀ a : Ix 10, 6 ≤ a.1 → mkV a = zs ⟨a.1 - 6, by omega⟩ := λ a h ↦ by dsimp only [mkV]; exact dif_neg (by omega)
  have vZ : ∀ a : Ix 10, 6 ≤ a.1 → a.1 < 6 + k → mkV a ∈ Z := λ a h1 h2 ↦ by
    rw [hmkV_ge6 a h1]; exact hzZ ⟨a.1 - 6, by omega⟩ (by dsimp only; omega)
  have hmkNe : ∀ a b : Ix 10, type2Z_ne k a b = true → mkV a ≠ mkV b := by
    intro a b hne
    simp only [type2Z_ne, andT, decide_eq_true_eq, bne_iff_ne] at hne
    rcases hne with ⟨⟨ha, hb⟩, hab⟩
    by_cases ha6 : a.1 < 6 <;> by_cases hb6 : b.1 < 6
    · rw [lt₆ a ha6, lt₆ b hb6]
      exact hbase6_inj.ne (λ h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [lt₆ a ha6]; exact ne_of_notMem_mem Z (hbase6_notZ ⟨a.1, ha6⟩) (vZ b (by omega) hb)
    · rw [lt₆ b hb6]; exact ne_of_mem_notMem Z (vZ a (by omega) ha) (hbase6_notZ ⟨b.1, hb6⟩)
    · rw [hmkV_ge6 a (by omega), hmkV_ge6 b (by omega)]
      exact hzne ⟨a.1 - 6, by omega⟩ ⟨b.1 - 6, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (λ h ↦ hab (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
  have hmkGood : ∀ a b : Ix 10, type2Z_good k a b = true → ∀ X ∈ ℋ, ¬ (mkV a ∈ X ∧ mkV b ∈ X) := by
    intro a b hg X hX
    simp only [type2Z_good, andT, orT, decide_eq_true_eq] at hg
    obtain ⟨i, _, rfl⟩ := mi.mp hX
    rcases hg.2 with ha6 | hb6
    · exact λ ⟨h1, _⟩ ↦ hZB _ (vZ a ha6 hg.1.1) i h1
    · exact λ ⟨_, h2⟩ ↦ hZB _ (vZ b hb6 hg.1.2) i h2
  have hmkAv : ∀ c : Ix 4, ∀ a : Ix 10, type2Z_avoids k c a = true → mkV a ∉ B c := by
    intro c a hav
    simp only [type2Z_avoids, andT, decide_eq_true_eq] at hav
    by_cases ha6 : a.1 < 6
    · rw [lt₆ a ha6]
      have hcond := hav.2
      have ha' : (⟨a.1, ha6⟩ : Ix 6).1 = a.1 := rfl
      have hL : ∀ b : Ix 6, b.1 = a.1 → base6 b ∉ B c := by
        intro b hb
        rw [← hb] at hcond
        fin_cases b <;> fin_cases c <;> dsimp only [base6] at hcond ⊢ <;>
          first
          | exact absurd hcond (by decide)
          | exact hv0_n3 | exact hp0_n1 | exact hp0_n2 | exact hp1_n0 | exact hp1_n2
          | exact hp2_n0 | exact hp2_n1
          | exact (hiB 0 u0 hu0).2 3 (by decide)
          | exact (hiB 1 u1 hu1).2 3 (by decide)
      exact hL ⟨a.1, ha6⟩ rfl
    · exact hZB _ (vZ a (by omega) hav.1) c
  let FZ := mfOfIdx ℋ B mkV (type2Z_ne k) hmkNe (type2Z_good k) hmkGood (type2Z_avoids k) hmkAv T hchk
  refine ⟨FZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv c
    obtain ⟨r, hr, rfl⟩ := hZsub v hv
    dsimp only [type2Z_covZ] at hcovZ
    have h1 := allT.mp hcovZ r (memFins r)
    simp only [hr, decide_true, Bool.not_true, falseOr] at h1
    have h2 := allT.mp h1 c (memFins c)
    have ⟨q, hq, hqr⟩ := anyT.mp h2
    rw [isMatched_mfOfIdx_iff]
    refine ⟨q, hq, ?_⟩
    simp only [orT, beq_iff_eq] at hqr
    have hz_eq : ∀ a : Ix 10, a.1 = 6 + r.1 → zs r = mkV a := λ a ha ↦ by
      rw [hmkV_ge6 a (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
    rcases hqr with hq1 | hq2
    · exact Or.inl (hz_eq q.1 hq1)
    · exact Or.inr (hz_eq q.2 hq2)
  · exact mfOfIdx_hit_subset Z (λ a ↦ 6 ≤ a.1 && a.1 < 6 + k)
      (λ a ha ↦ by simp only [andT, decide_eq_true_eq] at ha; exact vZ a ha.1 ha.2) hhitZ
  · intro i u hu c hc hm
    rw [isMatched_mfOfIdx_iff] at hm
    have ⟨q, hq, hu'⟩ := hm
    dsimp only [type2Z_noA] at hnoA
    have hc1 := allT.mp hnoA c (memFins c)
    have hne3 : (c == 3) = false := beq_false_of_ne hc
    rw [hne3, falseOr] at hc1
    have hqok := allT.mp hc1 q hq
    simp only [andT, bne_iff_ne] at hqok
    have hlt_q : q.1.1 < 6 + k ∧ q.2.1 < 6 + k := by
      have hchk' := hchk
      simp only [checkIdxTable, andT] at hchk'
      have hcOk := allT.mp hchk'.1 c (memFins c)
      have hqOk := allT.mp ((andT _ _).mp hcOk).1 q hq
      simp only [andT, type2Z_avoids, decide_eq_true_eq] at hqOk
      exact ⟨hqOk.1.2.1, hqOk.2.1⟩
    have hnotA : ∀ a : Ix 10, a.1 < 6 + k → a.1 ≠ 4 → a.1 ≠ 5 → mkV a ≠ u := by
      intro a halt h4 h5 heq
      by_cases ha6 : a.1 < 6
      · rw [lt₆ a ha6] at heq
        have ha4 : a.1 < 4 := by omega
        have hCmem : base6 ⟨a.1, ha6⟩ ∈ C := by
          rcases a with ⟨av, _⟩; dsimp only [base6] at ha4 ⊢
          match av with | 0 | 1 | 2 | 3 => simp [cE] | _ + 4 => omega
        exact hA_notC i u hu (heq ▸ hCmem)
      · exact hAZ i u hu (heq ▸ vZ a (by omega) halt)
    rcases hu' with rfl | rfl
    · exact hnotA q.1 hlt_q.1 hqok.1.1 hqok.1.2 rfl
    · exact hnotA q.2 hlt_q.2 hqok.2.1 hqok.2.2 rfl
  · intro u huZ hm
    rw [isMatched_mfOfIdx_iff] at hm
    have ⟨q, hq, hu'⟩ := hm
    dsimp only [type2Z_m3Ok] at hm3Ok
    have hqok := allT.mp hm3Ok q hq
    simp only [andT] at hqok
    have hstep : ∀ a : Ix 10,
        ((6 ≤ a.1 && a.1 < 6 + k) || (a.1 == 0) || (k == 4 && a.1 == 4) || (k == 3 && (a.1 == 4 || a.1 == 5))) = true →
        u = mkV a → u = v0 ∨ (#Z = 4 ∧ u = u0) ∨ (#Z = 3 ∧ (u = u0 ∨ u = u1)) := by
      intro a ha heq; subst heq
      simp only [orT, andT, decide_eq_true_eq, beq_iff_eq] at ha
      rcases ha with ((⟨h1, h2⟩ | h0) | ⟨hk4, h4⟩) | ⟨hk3, h4 | h5⟩
      · exact (huZ (vZ a h1 h2)).elim
      · have ha0 : a = 0 := Fin.ext h0; subst ha0; exact Or.inl (by rw [lt₆ 0 (by decide)]; rfl)
      · have ha4 : a = 4 := Fin.ext h4; subst ha4; exact Or.inr (Or.inl ⟨hk.trans hk4, by rw [lt₆ 4 (by decide)]; rfl⟩)
      · have ha4 : a = 4 := Fin.ext h4; subst ha4; exact Or.inr (Or.inr ⟨hk.trans hk3, Or.inl (by rw [lt₆ 4 (by decide)]; rfl)⟩)
      · have ha5 : a = 5 := Fin.ext h5; subst ha5; exact Or.inr (Or.inr ⟨hk.trans hk3, Or.inr (by rw [lt₆ 5 (by decide)]; rfl)⟩)
    rcases hu' with hu1' | hu2'
    · exact hstep q.1 hqok.1 hu1'
    · exact hstep q.2 hqok.2 hu2'
  · intro h3
    have hk3 : k = 3 := hk.symm.trans h3
    have ⟨h4, h5⟩ := h3hit hk3
    have hu0eq : mkV 4 = u0 := by rw [lt₆ 4 (by decide)]; rfl
    have hu1eq : mkV 5 = u1 := by rw [lt₆ 5 (by decide)]; rfl
    exact ⟨hu0eq ▸ isMatched_mfOfIdx_of_any 3 4 h4, hu1eq ▸ isMatched_mfOfIdx_of_any 3 5 h5⟩
  · intro h4
    have hk4 : k = 4 := hk.symm.trans h4
    have hu0eq : mkV 4 = u0 := by rw [lt₆ 4 (by decide)]; rfl
    exact hu0eq ▸ isMatched_mfOfIdx_of_any 3 4 (h4hit hk4)

private def type2C_blk (a : Ix 10) : Ix 4 := ⟨a.1 / 3, by omega⟩

private def type2C_ne (x3p : Bool) (hasW : Ix 3 → Bool) (a b : Ix 10) : Bool :=
  (x3p || (a.1 < 9 && b.1 < 9)) &&
  if type2C_blk a != type2C_blk b then true
  else if h : a.1 < 9 then
    hasW ⟨a.1 / 3, by omega⟩ && ((a.1 % 3 == 0 && b.1 % 3 == 2) || (a.1 % 3 == 2 && b.1 % 3 == 0))
  else false

private def type2C_good (x3p : Bool) (a b : Ix 10) : Bool :=
  (x3p || (a.1 < 9 && b.1 < 9)) && (type2C_blk a != type2C_blk b)

private def type2C_avoids (x3p : Bool) (c : Ix 4) (a : Ix 10) : Bool :=
  (x3p || a.1 < 9) && ((type2C_blk a).1 != c.1)

private def type2C_Tnone : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(3, 7)], [(1, 6)], [(0, 4)], [] ]

private def type2C_Tw1 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(3, 7), (9, 5)], [(1, 6)], [(0, 4)], [] ]

private def type2C_Tw2 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(3, 7)], [(1, 6), (9, 8)], [(0, 4)], [] ]

private def type2C_Tw0 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(3, 7)], [(1, 6)], [(0, 4), (9, 2)], [] ]

private def type2C_T111_z3 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(9, 6)], [(0, 6)], [(0, 3)], [] ]

private def type2C_T111_z4 : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(3, 6)], [(9, 6)], [(0, 3)], [] ]

private def type2C_T111_ot : Ix 4 → List (Ix 10 × Ix 10) :=
  ![ [(9, 6)], [(0, 6)], [(0, 3)], [(3, 6)] ]

private def type2C_baseHits (T : Ix 4 → List (Ix 10 × Ix 10)) : Bool :=
  idxHit10 T 2 0 && idxHit10 T 1 1 && idxHit10 T 0 3 && idxHit10 T 2 4 && idxHit10 T 1 6 && idxHit10 T 0 7

private lemma chk_t2c_none : checkIdxTable (type2C_ne false ![false, false, false]) (type2C_good false) (type2C_avoids false) type2C_Tnone = true ∧
    type2C_baseHits type2C_Tnone = true := by decide

private lemma chk_t2c_w1 : checkIdxTable (type2C_ne true ![false, true, false]) (type2C_good true) (type2C_avoids true) type2C_Tw1 = true ∧
    type2C_baseHits type2C_Tw1 = true ∧ idxHit10 type2C_Tw1 0 9 = true := by decide

private lemma chk_t2c_w2 : checkIdxTable (type2C_ne true ![false, false, true]) (type2C_good true) (type2C_avoids true) type2C_Tw2 = true ∧
    type2C_baseHits type2C_Tw2 = true ∧ idxHit10 type2C_Tw2 1 9 = true := by decide

private lemma chk_t2c_w0 : checkIdxTable (type2C_ne true ![true, false, false]) (type2C_good true) (type2C_avoids true) type2C_Tw0 = true ∧
    type2C_baseHits type2C_Tw0 = true ∧ idxHit10 type2C_Tw0 2 9 = true := by decide

private lemma chk_t2c_111_z3 : checkIdxTable (type2C_ne true ![false, false, false]) (type2C_good true) (type2C_avoids true) type2C_T111_z3 = true ∧
    idxHit10 type2C_T111_z3 1 0 = true ∧ idxHit10 type2C_T111_z3 2 0 = true ∧ idxHit10 type2C_T111_z3 2 3 = true ∧
    idxHit10 type2C_T111_z3 0 6 = true ∧ idxHit10 type2C_T111_z3 1 6 = true ∧ idxHit10 type2C_T111_z3 0 9 = true := by decide

private lemma chk_t2c_111_z4 : checkIdxTable (type2C_ne true ![false, false, false]) (type2C_good true) (type2C_avoids true) type2C_T111_z4 = true ∧
    idxHit10 type2C_T111_z4 2 0 = true ∧ idxHit10 type2C_T111_z4 0 3 = true ∧ idxHit10 type2C_T111_z4 2 3 = true ∧
    idxHit10 type2C_T111_z4 0 6 = true ∧ idxHit10 type2C_T111_z4 1 6 = true ∧ idxHit10 type2C_T111_z4 1 9 = true := by decide

private lemma chk_t2c_111_ot : checkIdxTable (type2C_ne true ![false, false, false]) (type2C_good true) (type2C_avoids true) type2C_T111_ot = true ∧
    idxHit10 type2C_T111_ot 1 0 = true ∧ idxHit10 type2C_T111_ot 2 0 = true ∧ idxHit10 type2C_T111_ot 2 3 = true ∧
    idxHit10 type2C_T111_ot 3 3 = true ∧ idxHit10 type2C_T111_ot 0 6 = true ∧ idxHit10 type2C_T111_ot 1 6 = true ∧
    idxHit10 type2C_T111_ot 0 9 = true := by decide

private lemma type2_mkFc {n : ℕ} (B : B4 n) (A : B4 n)
    (hiB : ∀ i : Ix 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Ix 4, j ≠ i → x ∉ B j)
    (x3p : Bool) (hasW : Ix 3 → Bool) (v : Ix 10 → Ix n)
    (hvA : ∀ a : Ix 10, (x3p = true ∨ a.1 < 9) → v a ∈ A (type2C_blk a))
    (hWne : ∀ i : Ix 3, hasW i = true → v ⟨3 * i.1, by omega⟩ ≠ v ⟨3 * i.1 + 2, by omega⟩)
    (T : Ix 4 → List (Ix 10 × Ix 10))
    (hchk : checkIdxTable (type2C_ne x3p hasW) (type2C_good x3p) (type2C_avoids x3p) T = true) :
    ∃ Fc : MatchFamily (Ω.image B) B,
      (∀ c, ∀ e ∈ Fc.M c, ∀ x ∈ e, ∃ i : Ix 4, x ∈ A i) ∧
      (∀ c a, idxHit10 T c a = true → isMatched Fc c (v a)) ∧
      (∀ c x, isMatched Fc c x → ∃ q ∈ T c, x = v q.1 ∨ x = v q.2) := by
  let ℋ := Ω.image B
  have hdA : ∀ i j : Ix 4, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x ≠ y := by
    intro i j hij x hx y hy h; subst h; exact (hiB i x hx).2 j hij.symm (hiB j x hy).1
  have hne : ∀ a b : Ix 10, type2C_ne x3p hasW a b = true → v a ≠ v b := by
    intro a b h
    simp only [type2C_ne, andT, orT, decide_eq_true_eq] at h
    rcases h with ⟨hguard, hrest⟩
    have ha_ok : x3p = true ∨ a.1 < 9 := hguard.imp id (λ h ↦ h.1)
    have hb_ok : x3p = true ∨ b.1 < 9 := hguard.imp id (λ h ↦ h.2)
    by_cases hblk : type2C_blk a ≠ type2C_blk b
    · exact hdA _ _ hblk _ (hvA a ha_ok) _ (hvA b hb_ok)
    · push Not at hblk
      have hbf : (type2C_blk a != type2C_blk b) = false := bne_eq_false_iff_eq.mpr hblk
      rw [if_neg (by simp [hbf])] at hrest
      split_ifs at hrest with ha9
      simp only [andT, orT, beq_iff_eq] at hrest
      have hdiv : a.1 / 3 = b.1 / 3 := congrArg Fin.val hblk
      have hW := hWne ⟨a.1 / 3, by omega⟩ hrest.1
      rcases hrest.2 with ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩
      · convert hW using 2 <;> exact Fin.ext (by dsimp only; omega)
      · convert hW.symm using 2 <;> exact Fin.ext (by dsimp only; omega)
  have hgood : ∀ a b : Ix 10, type2C_good x3p a b = true → ∀ X ∈ ℋ, ¬ (v a ∈ X ∧ v b ∈ X) := by
    intro a b hg X hX ⟨haX, hbX⟩
    simp only [type2C_good, andT, orT, decide_eq_true_eq, bne_iff_ne] at hg
    obtain ⟨k, _, rfl⟩ := mi.mp hX
    have haA := hvA a (hg.1.imp id (λ h ↦ h.1))
    have hbA := hvA b (hg.1.imp id (λ h ↦ h.2))
    by_cases hka : k = type2C_blk a
    · subst hka; exact (hiB _ _ hbA).2 _ hg.2 hbX
    · exact (hiB _ _ haA).2 _ hka haX
  have hav : ∀ c : Ix 4, ∀ a : Ix 10, type2C_avoids x3p c a = true → v a ∉ B c := by
    intro c a ha
    simp only [type2C_avoids, andT, orT, decide_eq_true_eq, bne_iff_ne] at ha
    exact (hiB _ _ (hvA a ha.1)).2 c (λ h ↦ ha.2 (congrArg Fin.val h).symm)
  let Fc := mfOfIdx ℋ B v (type2C_ne x3p hasW) hne (type2C_good x3p) hgood (type2C_avoids x3p) hav T hchk
  refine ⟨Fc, ?_, λ c a ha ↦ isMatched_mfOfIdx_of_any c a ha, λ c x hm ↦ (isMatched_mfOfIdx_iff c x).mp hm⟩
  intro c e he x hx
  dsimp only [Fc, mfOfIdx, mfOfPairs] at he
  obtain ⟨p, hp, rfl⟩ := mi.mp he
  have hp' := mSet.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
  have hchk' := hchk
  simp only [checkIdxTable, andT] at hchk'
  have hcOk := allT.mp hchk'.1 c (memFins c)
  have hqOk := allT.mp ((andT _ _).mp hcOk).1 q hq
  simp only [andT, type2C_avoids, orT, decide_eq_true_eq] at hqOk
  simp only [mI, m1] at hx
  rcases hx with rfl | rfl
  · exact ⟨type2C_blk q.1, hvA q.1 hqOk.1.2.1⟩
  · exact ⟨type2C_blk q.2, hvA q.2 hqOk.2.1⟩

/-- **Type II (`K_4` 3-Star at `v0` plus transversal `B 3` hitting `B 0, B 1, B 2` at `p0, p1, p2`, `m = 4`)**. -/
lemma solve_K4_type2 {n : ℕ} (B : B4 n)
    (injB : Inj B)
    (hB3 : Large B)
    (lin : Thin B)
    (v0 p0 p1 p2 : Ix n)
    (hv0_0 : v0 ∈ B 0) (hv0_1 : v0 ∈ B 1) (hv0_2 : v0 ∈ B 2) (hv0_n3 : v0 ∉ B 3)
    (hp0 : p0 ∈ B 0 ∩ B 3) (hp1 : p1 ∈ B 1 ∩ B 3) (hp2 : p2 ∈ B 2 ∩ B 3) :
    ∃ F : MatchFamily (Ω.image B) B,
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ((Ω.image B).filter (λ X ↦ v ∈ X)), (#X - 1)) + cov F v := by
  let ℋ := Ω.image B
  have hm0 : p0 ∈ B 0 ∧ p0 ∈ B 3 := mb.mp hp0
  have hm1 : p1 ∈ B 1 ∧ p1 ∈ B 3 := mb.mp hp1
  have hm2 : p2 ∈ B 2 ∧ p2 ∈ B 3 := mb.mp hp2
  have dv0_p0 : v0 ≠ p0 := λ h ↦ hv0_n3 (h ▸ hm0.2)
  have dv0_p1 : v0 ≠ p1 := λ h ↦ hv0_n3 (h ▸ hm1.2)
  have dv0_p2 : v0 ≠ p2 := λ h ↦ hv0_n3 (h ▸ hm2.2)
  have hp0_n1 : p0 ∉ B 1 := λ h ↦ dv0_p0 (leOne.mp (lin 0 1 (by decide)) v0 (mb.mpr ⟨hv0_0, hv0_1⟩) p0 (mb.mpr ⟨hm0.1, h⟩))
  have hp0_n2 : p0 ∉ B 2 := λ h ↦ dv0_p0 (leOne.mp (lin 0 2 (by decide)) v0 (mb.mpr ⟨hv0_0, hv0_2⟩) p0 (mb.mpr ⟨hm0.1, h⟩))
  have hp1_n0 : p1 ∉ B 0 := λ h ↦ dv0_p1 (leOne.mp (lin 0 1 (by decide)) v0 (mb.mpr ⟨hv0_0, hv0_1⟩) p1 (mb.mpr ⟨h, hm1.1⟩))
  have hp1_n2 : p1 ∉ B 2 := λ h ↦ dv0_p1 (leOne.mp (lin 1 2 (by decide)) v0 (mb.mpr ⟨hv0_1, hv0_2⟩) p1 (mb.mpr ⟨hm1.1, h⟩))
  have hp2_n0 : p2 ∉ B 0 := λ h ↦ dv0_p2 (leOne.mp (lin 0 2 (by decide)) v0 (mb.mpr ⟨hv0_0, hv0_2⟩) p2 (mb.mpr ⟨h, hm2.1⟩))
  have hp2_n1 : p2 ∉ B 1 := λ h ↦ dv0_p2 (leOne.mp (lin 1 2 (by decide)) v0 (mb.mpr ⟨hv0_1, hv0_2⟩) p2 (mb.mpr ⟨h, hm2.1⟩))
  have dp01 : p0 ≠ p1 := λ h ↦ hp0_n1 (h ▸ hm1.1)
  have dp02 : p0 ≠ p2 := λ h ↦ hp0_n2 (h ▸ hm2.1)
  have dp12 : p1 ≠ p2 := λ h ↦ hp1_n2 (h ▸ hm2.1)
  let C : Vs n := {v0, p0, p1, p2}
  let A : B4 n := λ i ↦ B i \ C
  have hiB : ∀ i : Ix 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Ix 4, j ≠ i → x ∉ B j := by
    intro i x hx
    have ⟨hxBi, hxC⟩ := md.mp hx
    refine ⟨hxBi, λ j hji hxBj ↦ hxC ?_⟩
    have uQ : ∀ {a b : Ix 4} {q : Ix n}, a ≠ b → q ∈ B a ∩ B b → x ∈ B a → x ∈ B b → x = q :=
      λ {a b q} hab hq hxa hxb ↦ leOne.mp (lin a b hab) x (mb.mpr ⟨hxa, hxb⟩) q hq
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_eq_mk, ne_eq, not_true_eq_false] at hji <;>
      try exact (hji rfl).elim
    all_goals
      simp only [C, mI, m1]
      first
      | exact Or.inl (uQ (by decide) (mb.mpr ⟨hv0_0, hv0_1⟩) hxBi hxBj)
      | exact Or.inl (uQ (by decide) (mb.mpr ⟨hv0_0, hv0_1⟩) hxBj hxBi)
      | exact Or.inl (uQ (by decide) (mb.mpr ⟨hv0_0, hv0_2⟩) hxBi hxBj)
      | exact Or.inl (uQ (by decide) (mb.mpr ⟨hv0_0, hv0_2⟩) hxBj hxBi)
      | exact Or.inl (uQ (by decide) (mb.mpr ⟨hv0_1, hv0_2⟩) hxBi hxBj)
      | exact Or.inl (uQ (by decide) (mb.mpr ⟨hv0_1, hv0_2⟩) hxBj hxBi)
      | exact Or.inr (Or.inl (uQ (by decide) hp0 hxBi hxBj))
      | exact Or.inr (Or.inl (uQ (by decide) hp0 hxBj hxBi))
      | exact Or.inr (Or.inr (Or.inl (uQ (by decide) hp1 hxBi hxBj)))
      | exact Or.inr (Or.inr (Or.inl (uQ (by decide) hp1 hxBj hxBi)))
      | exact Or.inr (Or.inr (Or.inr (uQ (by decide) hp2 hxBi hxBj)))
      | exact Or.inr (Or.inr (Or.inr (uQ (by decide) hp2 hxBj hxBi)))
  have hA0_card : #(A 0) + 2 = #(B 0) := by
    have h : B 0 ∩ C = {v0, p0} := by
      ext x; simp only [mb, C, mI, m1]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    have hc := partC (B 0) C
    rw [h, card_pair dv0_p0] at hc; exact hc
  have hA1_card : #(A 1) + 2 = #(B 1) := by
    have h : B 1 ∩ C = {v0, p1} := by
      ext x; simp only [mb, C, mI, m1]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    have hc := partC (B 1) C
    rw [h, card_pair dv0_p1] at hc; exact hc
  have hA2_card : #(A 2) + 2 = #(B 2) := by
    have h : B 2 ∩ C = {v0, p2} := by
      ext x; simp only [mb, C, mI, m1]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    have hc := partC (B 2) C
    rw [h, card_pair dv0_p2] at hc; exact hc
  have hA3_card : #(A 3) + 3 = #(B 3) := by
    have h : B 3 ∩ C = {p0, p1, p2} := by
      ext x; simp only [mb, C, mI, m1]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp_all
    have hc := partC (B 3) C
    rw [h, insC (by simp [dp01, dp02]), card_pair dp12] at hc; exact hc
  -- Pick u0 ∈ A 0, u1 ∈ A 1, u2 ∈ A 2 (always exist since |B i| ≥ 3 -> |A i| ≥ 1!)
  have ⟨u0, hu0⟩ := posC.mp (by have := hB3 0; omega : 0 < #(A 0))
  have ⟨u1, hu1⟩ := posC.mp (by have := hB3 1; omega : 0 < #(A 1))
  have ⟨u2, hu2⟩ := posC.mp (by have := hB3 2; omega : 0 < #(A 2))
  -- Pick optional second element w_i ∈ (A i).erase u_i when |A i| ≥ 2
  let secOpt (i : Ix 3) (ui : Ix n) (hui : ui ∈ A i.castSucc) : Option (Ix n) :=
    if h : 2 ≤ (A i.castSucc).card then
      some (posC.mp (by rw [card_erase_of_mem hui]; omega : 0 < ((A i.castSucc).erase ui).card)).choose
    else none
  let w0Opt := secOpt 0 u0 hu0
  let w1Opt := secOpt 1 u1 hu1
  let w2Opt := secOpt 2 u2 hu2
  have hsec_spec : ∀ (i : Ix 3) (ui : Ix n) (hui : ui ∈ A i.castSucc) (w : Ix n),
      secOpt i ui hui = some w → w ∈ A i.castSucc ∧ w ≠ ui ∧ 2 ≤ (A i.castSucc).card := by
    intro i ui hui w hw
    dsimp only [secOpt] at hw
    split_ifs at hw with h
    injection hw with heq; subst heq
    have hmem := (posC.mp (by rw [card_erase_of_mem hui]; omega : 0 < ((A i.castSucc).erase ui).card)).choose_spec
    exact ⟨(meS.mp hmem).2, (meS.mp hmem).1, h⟩
  have hsec_eq2 : ∀ (i : Ix 3) (ui : Ix n) (hui : ui ∈ A i.castSucc) (x : Ix n),
      (A i.castSucc).card = 2 → x ∈ A i.castSucc → x ≠ ui → secOpt i ui hui = some x := by
    intro i ui hui x h2 hx hne
    dsimp only [secOpt]; rw [dif_pos (by omega)]
    congr 1
    have hc1 : ((A i.castSucc).erase ui).card = 1 := by rw [card_erase_of_mem hui, h2]
    exact leOne.mp (by omega) _ (posC.mp (by omega)).choose_spec _ (meS.mpr ⟨hne, hx⟩)
  -- Partner p_a i: if |A i| = 2 use w_i, else use u_i!
  let pa0 : Ix n := if #(A 0) = 2 then w0Opt.getD u0 else u0
  let pa1 : Ix n := if #(A 1) = 2 then w1Opt.getD u1 else u1
  let pa2 : Ix n := if #(A 2) = 2 then w2Opt.getD u2 else u2
  have hpa0_mem : pa0 ∈ A 0 := by
    dsimp only [pa0]; split_ifs with h
    · cases hw : w0Opt with
      | none => exact hu0
      | some w => exact (hsec_spec 0 u0 hu0 w hw).1
    · exact hu0
  have hpa1_mem : pa1 ∈ A 1 := by
    dsimp only [pa1]; split_ifs with h
    · cases hw : w1Opt with
      | none => exact hu1
      | some w => exact (hsec_spec 1 u1 hu1 w hw).1
    · exact hu1
  have hpa2_mem : pa2 ∈ A 2 := by
    dsimp only [pa2]; split_ifs with h
    · cases hw : w2Opt with
      | none => exact hu2
      | some w => exact (hsec_spec 2 u2 hu2 w hw).1
    · exact hu2
  -- Optional x3 when (B 3).card = 4 (i.e. (A 3).card = 1)
  let x3Opt : Option (Ix n) :=
    if h : #(B 3) = 4 then some (posC.mp (by omega : 0 < #(A 3))).choose else none
  have hx3_spec : ∀ x, x3Opt = some x → x ∈ A 3 ∧ #(B 3) = 4 := by
    intro x hx; dsimp only [x3Opt] at hx
    split_ifs at hx with h
    injection hx with heq; subst heq
    exact ⟨(posC.mp (by omega : 0 < #(A 3))).choose_spec, h⟩
  have hx3_uniq : ∀ x, #(B 3) = 4 → x ∈ A 3 → x3Opt = some x := by
    intro x h4 hx; dsimp only [x3Opt]; rw [dif_pos h4]; congr 1
    exact leOne.mp (by omega) _ (posC.mp (by omega)).choose_spec _ hx
  -- Helpers for disjointness of A 0, A 1, A 2, A 3, C, Z
  let Z : Vs n := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  have hZB : ∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i := by
    intro v hv i; have h := (md.mp hv).2; simp only [mOr, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hfreeZ : ∀ z ∈ Z, ∀ w : Ix n, ∀ X ∈ ℋ, ¬ (z ∈ X ∧ w ∈ X) := by
    intro z hz w X hX ⟨hzX, _⟩; obtain ⟨i, _, rfl⟩ := mi.mp hX; exact hZB z hz i hzX
  have hnot_in_H_A : ∀ i j : Ix 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ w ∈ X) := by
    intro i j hij u hu w hw X hX ⟨huX, hwX⟩
    obtain ⟨k, _, rfl⟩ := mi.mp hX
    by_cases hki : k = i
    · subst hki; exact (hiB j w hw).2 k hij hwX
    · exact (hiB i u hu).2 k hki huX
  have hdA : ∀ i j : Ix 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, u ≠ w := by
    intro i j hij u hu w hw heq; subst heq
    exact (hiB i u hu).2 j hij.symm (hiB j u hw).1
  have hAZ : ∀ i : Ix 4, ∀ u ∈ A i, u ∉ Z := λ i u hu hZ ↦ hZB u hZ i (hiB i u hu).1
  have hC_notZ : ∀ v ∈ C, v ∉ Z := by
    intro v hv hZ; simp only [C, mI, m1] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hZB v hZ 0 hv0_0
    · exact hZB v hZ 0 hm0.1
    · exact hZB v hZ 1 hm1.1
    · exact hZB v hZ 2 hm2.1
  have hA_notC : ∀ i : Ix 4, ∀ u ∈ A i, u ∉ C := λ i u hu ↦ (md.mp hu).2
  -- Step A: Build F_Z covering all of Z!
  -- Uses ONLY {p1,p2} in M0, {p0,p2} in M1, {p0,p1} in M2, and:
  --   z=0,2,even≥6: nothing in M3
  --   z=1,odd≥5: only v0 in M3
  --   z=4: only v0, u0 in M3
  --   z=3: only v0, u0, u1 in M3
  have hFZ_exists : ∃ FZ : MatchFamily ℋ B,
      (∀ v ∈ Z, ∀ c : Ix 4, isMatched FZ c v) ∧
      (∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z) ∧
      (∀ i : Ix 4, ∀ u ∈ A i, ∀ c : Ix 4, c ≠ 3 → ¬ isMatched FZ c u) ∧
      (∀ u : Ix n, u ∉ Z → isMatched FZ 3 u →
        u = v0 ∨ (#Z = 4 ∧ u = u0) ∨ (#Z = 3 ∧ (u = u0 ∨ u = u1))) ∧
      (#Z = 3 → isMatched FZ 3 u0 ∧ isMatched FZ 3 u1) ∧
      (#Z = 4 → isMatched FZ 3 u0) := by
    have hbuildZ := type2_build_FZ B C A Z v0 p0 p1 p2 u0 u1 rfl hZB hC_notZ hAZ hA_notC
      hu0 hu1 hiB hv0_n3 hp0_n1 hp0_n2 hp1_n0 hp1_n2 hp2_n0 hp2_n1 dv0_p0 dv0_p1 dv0_p2 dp01 dp02 dp12
    by_cases hz0 : #Z = 0
    · refine ⟨emptyMF ℋ B, ?_, by simp [emptyMF], λ _ _ _ _ _ ↦ isMatched_emptyMF _ _,
        λ _ _ h ↦ (isMatched_emptyMF _ _ h).elim, by omega, by omega⟩
      intro v hv; have := posC.mpr ⟨v, hv⟩; omega
    by_cases hz1 : #Z = 1
    · have ⟨z0, zE⟩ := card_eq_one.mp hz1
      have z0m : z0 ∈ Z := zE ▸ by simp
      exact hbuildZ 1 hz1 ![z0, v0, v0, v0]
        (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> omega)
        (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only at hr hs <;> omega)
        (λ v hv ↦ by rw [zE, m1] at hv; exact ⟨0, by omega, hv⟩)
        type2Z_T1 chk_t2z_1.1 chk_t2z_1.2.1 chk_t2z_1.2.2.1 chk_t2z_1.2.2.2.1 chk_t2z_1.2.2.2.2 (by omega) (by omega)
    by_cases hz2 : #Z = 2
    · have ⟨z0, z1, hz01, zE⟩ := card_eq_two.mp hz2
      have z0m : z0 ∈ Z := zE ▸ by simp
      have z1m : z1 ∈ Z := zE ▸ by simp
      exact hbuildZ 2 hz2 ![z0, z1, v0, v0]
        (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> omega)
        (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr hs ⊢ <;> omega)
        (λ v hv ↦ by rw [zE] at hv; simp only [mI, m1] at hv; rcases hv with rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩)
        type2Z_T2 chk_t2z_2.1 chk_t2z_2.2.1 chk_t2z_2.2.2.1 chk_t2z_2.2.2.2.1 chk_t2z_2.2.2.2.2 (by omega) (by omega)
    by_cases hz3 : #Z = 3
    · have ⟨z0, z1, z2, hz01, hz02, hz12, zE⟩ := exists_three_of_card_eq_three hz3
      have z0m : z0 ∈ Z := zE ▸ by simp
      have z1m : z1 ∈ Z := zE ▸ by simp
      have z2m : z2 ∈ Z := zE ▸ by simp
      exact hbuildZ 3 hz3 ![z0, z1, z2, v0]
        (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> first | omega | exact z0m | exact z1m | exact z2m)
        (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr hs ⊢ <;> first | omega | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz12 | exact hz12.symm)
        (λ v hv ↦ by rw [zE] at hv; simp only [mI, m1] at hv; rcases hv with rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩)
        type2Z_T3 chk_t2z_3.1 chk_t2z_3.2.1 chk_t2z_3.2.2.1 chk_t2z_3.2.2.2.1 chk_t2z_3.2.2.2.2 (λ _ ↦ chk_t2z_3_hits) (by omega)
    by_cases hz4 : #Z = 4
    · have ⟨z0, z1, z2, z3, hz01, hz02, hz03, hz12, hz13, hz23, zE⟩ := exists_four_of_card_eq_four hz4
      have z0m : z0 ∈ Z := zE ▸ by simp
      have z1m : z1 ∈ Z := zE ▸ by simp
      have z2m : z2 ∈ Z := zE ▸ by simp
      have hz3Z : z3 ∈ Z := zE ▸ by simp
      exact hbuildZ 4 hz4 ![z0, z1, z2, z3]
        (λ r _ ↦ by fin_cases r; exact z0m; exact z1m; exact z2m; exact hz3Z)
        (λ r s _ _ hrs ↦ by fin_cases r <;> fin_cases s <;> simp only <;> first
          | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz03 | exact hz03.symm
          | exact hz12 | exact hz12.symm | exact hz13 | exact hz13.symm | exact hz23 | exact hz23.symm)
        (λ v hv ↦ by rw [zE] at hv; simp only [mI, m1] at hv; rcases hv with rfl | rfl | rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩; exact ⟨3, by omega, rfl⟩)
        type2Z_T4 chk_t2z_4.1 chk_t2z_4.2.1 chk_t2z_4.2.2.1 chk_t2z_4.2.2.2.1 chk_t2z_4.2.2.2.2 (by omega) (λ _ ↦ chk_t2z_4_hits)
    · have hbig : (#Z % 2 = 1 ∧ 4 ≤ #Z) ∨ (#Z % 2 = 0 ∧ 5 ≤ #Z) := by omega
      let wZ (c : Ix 4) : Ix n := match c.1 with | 0 => p1 | 1 => p2 | 2 => p0 | _ => v0
      have ⟨FZ, hFZ_cov, hFZ_out, hFZ_hitZ⟩ := circleZFamily ℋ B Z
        (λ X hX ↦ by obtain ⟨i, _, rfl⟩ := mi.mp hX; exact dL.mpr λ v hv ↦ hZB v hv i)
        (λ c ↦ dL.mpr λ v hv ↦ hZB v hv c)
        wZ
        (λ c ↦ by fin_cases c <;> dsimp only [wZ] <;> exact hC_notZ _ (by simp [C]))
        (λ c ↦ by fin_cases c <;> dsimp only [wZ] <;> assumption)
        hbig
      refine ⟨FZ, hFZ_cov, hFZ_hitZ, ?_, ?_, by omega, by omega⟩
      · intro i u hu c hc hm
        obtain ⟨_, rfl⟩ := hFZ_out c u (hAZ i u hu) hm
        fin_cases c <;> dsimp only [wZ] at hu ⊢ <;> first | exact (hc rfl).elim | exact hA_notC i _ hu (by simp [C])
      · intro u huZ hm
        obtain ⟨_, rfl⟩ := hFZ_out 3 u huZ hm
        exact Or.inl rfl
  have ⟨FZ, hFZ_cov, hFZ_hitZ, hFZ_noA, hFZ_M3, hFZ_z3, hFZ_z4⟩ := hFZ_exists
  -- Step B: Build F_core purely inside A 0 ∪ A 1 ∪ A 2 ∪ A 3 (disjoint from C and Z)!
  -- Notice: if x3 exists and |A 1| ≥ 2, add (x3, w1) to M0 (w1 ∈ A 1 \ {u1});
  --         if x3 exists and |A 1| = 1, |A 2| ≥ 2, add (x3, w2) to M1;
  --         if x3 exists and |A 1| = |A 2| = 1, |A 0| ≥ 2, add (x3, w0) to M2;
  --         if x3 exists and |A 0| = |A 1| = |A 2| = 1:
  --           z = 3: M0=[(x3,u2)], M1=[(u0,u2)], M2=[(u0,u1)], M3=[]
  --           z = 4: M0=[(u1,u2)], M1=[(x3,u2)], M2=[(u0,u1)], M3=[]
  --           else:  M0=[(x3,u2)], M1=[(u0,u2)], M2=[(u0,u1)], M3=[(u1,u2)]
  -- Helper: check coverage sufficiency for Type II!
  have cS : ∀ F : MatchFamily ℋ B,
      (∀ v ∈ Z, ∀ c : Ix 4, isMatched F c v) →
      (#(A 0) = 1 → 2 ≤ cov F u0) →
      (#(A 1) = 1 → 2 ≤ cov F u1) →
      (#(A 2) = 1 → 2 ≤ cov F u2) →
      (#(A 0) = 2 → 1 ≤ cov F u0 ∧ ∀ w, w0Opt = some w → 1 ≤ cov F w) →
      (#(A 1) = 2 → 1 ≤ cov F u1 ∧ ∀ w, w1Opt = some w → 1 ≤ cov F w) →
      (#(A 2) = 2 → 1 ≤ cov F u2 ∧ ∀ w, w2Opt = some w → 1 ≤ cov F w) →
      (∀ x, x3Opt = some x → 1 ≤ cov F x) →
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1)) + cov F v := by
    intro F hZ' ha01 ha11 ha21 ha02 ha12 ha22 hx3' v
    rw [sum_deg_four B injB v]
    by_cases hvZ : v ∈ Z
    · have := cov_eq_m_of_forall (hZ' v hvZ); omega
    · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by by_contra h; exact hvZ (md.mpr ⟨iu _, h⟩)
      by_cases hvC : v ∈ C
      · have h2 : ∃ i j : Ix 4, i ≠ j ∧ v ∈ B i ∧ v ∈ B j := by
          simp only [C, mI, m1] at hvC
          rcases hvC with rfl | rfl | rfl | rfl
          · exact ⟨0, 1, by decide, hv0_0, hv0_1⟩
          · exact ⟨0, 3, by decide, hm0.1, hm0.2⟩
          · exact ⟨1, 3, by decide, hm1.1, hm1.2⟩
          · exact ⟨2, 3, by decide, hm2.1, hm2.2⟩
        have ⟨i, j, hij, hvi, hvj⟩ := h2
        have hsum := sum_le_sum_of_subset (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0)
          (subset_univ ({i, j} : Finset (Ix 4)))
        rw [sum_pair hij, if_pos hvi, if_pos hvj] at hsum
        have := hB3 i; have := hB3 j; omega
      · have hsingle : ∀ i : Ix 4, v ∈ B i → #(B i) - 1 ≤ ∑ k : Ix 4, if v ∈ B k then #(B k) - 1 else 0 := by
          intro i hvi
          have := single_le_sum (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0)
            (λ _ _ ↦ Nat.zero_le _) (iu i)
          rwa [if_pos hvi] at this
        simp only [mOr] at hvU
        rcases hvU with ((h0 | h1) | h2) | h3
        · have hvA : v ∈ A 0 := md.mpr ⟨h0, hvC⟩
          have hs := hsingle 0 h0
          by_cases hc1 : #(A 0) = 1
          · have hveq : v = u0 := leOne.mp (by omega) v hvA u0 hu0
            subst hveq; have := ha01 hc1; omega
          · by_cases hc2 : #(A 0) = 2
            · by_cases hveq : v = u0
              · subst hveq; have := (ha02 hc2).1; omega
              · have := (ha02 hc2).2 v (hsec_eq2 0 u0 hu0 v hc2 hvA hveq); omega
            · have := posC.mpr ⟨v, hvA⟩; omega
        · have hvA : v ∈ A 1 := md.mpr ⟨h1, hvC⟩
          have hs := hsingle 1 h1
          by_cases hc1 : #(A 1) = 1
          · have hveq : v = u1 := leOne.mp (by omega) v hvA u1 hu1
            subst hveq; have := ha11 hc1; omega
          · by_cases hc2 : #(A 1) = 2
            · by_cases hveq : v = u1
              · subst hveq; have := (ha12 hc2).1; omega
              · have := (ha12 hc2).2 v (hsec_eq2 1 u1 hu1 v hc2 hvA hveq); omega
            · have := posC.mpr ⟨v, hvA⟩; omega
        · have hvA : v ∈ A 2 := md.mpr ⟨h2, hvC⟩
          have hs := hsingle 2 h2
          by_cases hc1 : #(A 2) = 1
          · have hveq : v = u2 := leOne.mp (by omega) v hvA u2 hu2
            subst hveq; have := ha21 hc1; omega
          · by_cases hc2 : #(A 2) = 2
            · by_cases hveq : v = u2
              · subst hveq; have := (ha22 hc2).1; omega
              · have := (ha22 hc2).2 v (hsec_eq2 2 u2 hu2 v hc2 hvA hveq); omega
            · have := posC.mpr ⟨v, hvA⟩; omega
        · have hvA : v ∈ A 3 := md.mpr ⟨h3, hvC⟩
          have hs := hsingle 3 h3
          have hpos := posC.mpr ⟨v, hvA⟩
          by_cases h4 : #(B 3) = 4
          · have := hx3' v (hx3_uniq v h4 hvA); omega
          · omega
  -- Helper: finish from ANY `Fcore` whose edges are inside `A 0 ∪ A 1 ∪ A 2 ∪ A 3` and disjoint from FZ on M3!
  have hfinish : ∀ (Fcore : MatchFamily ℋ B),
      (∀ c, ∀ e ∈ Fcore.M c, ∀ v ∈ e, ∃ i : Ix 4, v ∈ A i) →
      (∀ v, ¬ (isMatched Fcore 3 v ∧ isMatched FZ 3 v)) →
      (#(A 0) = 1 → 2 ≤ cov Fcore u0 + cov FZ u0) →
      (#(A 1) = 1 → 2 ≤ cov Fcore u1 + cov FZ u1) →
      (#(A 2) = 1 → 2 ≤ cov Fcore u2 + cov FZ u2) →
      (#(A 0) = 2 → 1 ≤ cov Fcore u0 ∧ ∀ w, w0Opt = some w → 1 ≤ cov Fcore w) →
      (#(A 1) = 2 → 1 ≤ cov Fcore u1 ∧ ∀ w, w1Opt = some w → 1 ≤ cov Fcore w) →
      (#(A 2) = 2 → 1 ≤ cov Fcore u2 ∧ ∀ w, w2Opt = some w → 1 ≤ cov Fcore w) →
      (∀ x, x3Opt = some x → 1 ≤ cov Fcore x) →
      ∃ F : MatchFamily ℋ B,
        ∀ v : Ix n, 4 ≤ (∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1)) + cov F v := by
    intro Fcore hcoreA hdisj3 h01 h11 h21 h02 h12 h22 hx3'
    have vD : ∀ c v, ¬ (isMatched Fcore c v ∧ isMatched FZ c v) := by
      intro c v ⟨h1, h2⟩
      by_cases hc3 : c = 3
      · subst hc3; exact hdisj3 v ⟨h1, h2⟩
      · have ⟨i, hi⟩ := hcoreA c _ h1.choose_spec.1 v h1.choose_spec.2
        exact hFZ_noA i v hi c hc3 h2
    have eD : ∀ c₁ c₂, Dj (Fcore.M c₁) (FZ.M c₂) := by
      intro c₁ c₂; rw [dL]; intro e h1 h2
      have ⟨x, hx, hxZ⟩ := hFZ_hitZ c₂ e h2
      have ⟨i, hi⟩ := hcoreA c₁ e h1 x hx
      exact hAZ i x hi hxZ
    refine ⟨unionMF Fcore FZ vD eD, cS _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro v hv c; rw [isMatched_unionMF_iff]; exact Or.inr (hFZ_cov v hv c)
    · intro h; rw [cov_unionMF]; exact h01 h
    · intro h; rw [cov_unionMF]; exact h11 h
    · intro h; rw [cov_unionMF]; exact h21 h
    · intro h; rw [cov_unionMF]; refine ⟨by have := (h02 h).1; omega, λ w hw ↦ by rw [cov_unionMF]; have := (h02 h).2 w hw; omega⟩
    · intro h; rw [cov_unionMF]; refine ⟨by have := (h12 h).1; omega, λ w hw ↦ by rw [cov_unionMF]; have := (h12 h).2 w hw; omega⟩
    · intro h; rw [cov_unionMF]; refine ⟨by have := (h22 h).1; omega, λ w hw ↦ by rw [cov_unionMF]; have := (h22 h).2 w hw; omega⟩
    · intro x hx; rw [cov_unionMF]; have := hx3' x hx; omega
  -- Helper: check cross-block pair non-equality
  have hpair_block_ne : ∀ {i₁ j₁ i₂ j₂ : Ix 4} {a b c d : Ix n},
      a ∈ A i₁ → b ∈ A j₁ → c ∈ A i₂ → d ∈ A j₂ →
      ({i₁, j₁} : Finset (Ix 4)) ≠ {i₂, j₂} →
      ({a, b} : Vs n) ≠ {c, d} := by
    intro i₁ j₁ i₂ j₂ a b c d ha hb hc hd hne h
    rw [pair_ne_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hi : i₁ = i₂ := by by_contra h'; exact hdA i₁ i₂ h' a ha a hc rfl
      have hj : j₁ = j₂ := by by_contra h'; exact hdA j₁ j₂ h' b hb b hd rfl
      exact hne (by subst hi; subst hj; rfl)
    · have hi : i₁ = j₂ := by by_contra h'; exact hdA i₁ j₂ h' a ha a hd rfl
      have hj : j₁ = i₂ := by by_contra h'; exact hdA j₁ i₂ h' b hb b hc rfl
      exact hne (by subst hi; subst hj; exact pair_comm _ _)
  -- Helper to verify `pa0, pa1, pa2` hit `w_i` when `(A i).card = 2`
  have hpa0_eq : ∀ w, #(A 0) = 2 → w0Opt = some w → pa0 = w := λ w h2 hw ↦ by simp [pa0, h2, hw]
  have hpa1_eq : ∀ w, #(A 1) = 2 → w1Opt = some w → pa1 = w := λ w h2 hw ↦ by simp [pa1, h2, hw]
  have hpa2_eq : ∀ w, #(A 2) = 2 → w2Opt = some w → pa2 = w := λ w h2 hw ↦ by simp [pa2, h2, hw]
  have hpa0_eq_u : #(A 0) = 1 → pa0 = u0 := λ h1 ↦ by simp [pa0, show #(A 0) ≠ 2 by omega]
  have hpa1_eq_u : #(A 1) = 1 → pa1 = u1 := λ h1 ↦ by simp [pa1, show #(A 1) ≠ 2 by omega]
  have hpa2_eq_u : #(A 2) = 1 → pa2 = u2 := λ h1 ↦ by simp [pa2, show #(A 2) ≠ 2 by omega]
  -- Case split on x3Opt and |A i| using certified `type2_mkFc`!
  let mkVC (w0 w1 w2 x3 : Ix n) (a : Ix 10) : Ix n :=
    match a.1 with
    | 0 => u0 | 1 => pa0 | 2 => w0 | 3 => u1 | 4 => pa1 | 5 => w1
    | 6 => u2 | 7 => pa2 | 8 => w2 | _ => x3
  have hmkVC_A : ∀ w0 w1 w2 x3 (x3p : Bool),
      w0 ∈ A 0 → w1 ∈ A 1 → w2 ∈ A 2 → (x3p = true → x3 ∈ A 3) →
      ∀ a : Ix 10, (x3p = true ∨ a.1 < 9) → mkVC w0 w1 w2 x3 a ∈ A (type2C_blk a) := by
    intro w0 w1 w2 x3 x3p hw0 hw1 hw2 hx3' a hok
    rcases a with ⟨av, hav⟩; dsimp only [mkVC, type2C_blk] at hok ⊢
    match av with
    | 0 => exact hu0 | 1 => exact hpa0_mem | 2 => exact hw0
    | 3 => exact hu1 | 4 => exact hpa1_mem | 5 => exact hw1
    | 6 => exact hu2 | 7 => exact hpa2_mem | 8 => exact hw2
    | 9 => exact hx3' (hok.resolve_right (by omega))
    | _ + 10 => omega
  have hfinish_base : ∀ (x3p : Bool) (hasW : Ix 3 → Bool) (w0 w1 w2 x3 : Ix n)
      (hw0 : w0 ∈ A 0) (hw1 : w1 ∈ A 1) (hw2 : w2 ∈ A 2) (hx3' : x3p = true → x3 ∈ A 3)
      (hWne : ∀ i : Ix 3, hasW i = true → mkVC w0 w1 w2 x3 ⟨3 * i.1, by omega⟩ ≠ mkVC w0 w1 w2 x3 ⟨3 * i.1 + 2, by omega⟩)
      (T : Ix 4 → List (Ix 10 × Ix 10))
      (hchk : checkIdxTable (type2C_ne x3p hasW) (type2C_good x3p) (type2C_avoids x3p) T = true)
      (hT3 : T 3 = [])
      (hbase : type2C_baseHits T = true)
      (hx3_ok : ∀ x, x3Opt = some x → ∃ c : Ix 4, x = x3 ∧ idxHit10 T c 9 = true),
      ∃ F : MatchFamily ℋ B,
        ∀ v : Ix n, 4 ≤ (∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1)) + cov F v := by
    intro x3p hasW w0 w1 w2 x3 hw0 hw1 hw2 hx3' hWne T hchk hT3 hbase hx3_ok
    have ⟨Fc, hFcA, fH, hFcinv⟩ := type2_mkFc B A hiB x3p hasW (mkVC w0 w1 w2 x3)
      (hmkVC_A w0 w1 w2 x3 x3p hw0 hw1 hw2 hx3') hWne T hchk
    simp only [type2C_baseHits, andT] at hbase
    have hm20 : isMatched Fc 2 u0 := fH 2 0 hbase.1.1.1.1.1
    have hm11 : isMatched Fc 1 pa0 := fH 1 1 hbase.1.1.1.1.2
    have hm03 : isMatched Fc 0 u1 := fH 0 3 hbase.1.1.1.2
    have hm24 : isMatched Fc 2 pa1 := fH 2 4 hbase.1.1.2
    have hm16 : isMatched Fc 1 u2 := fH 1 6 hbase.1.2
    have hm07 : isMatched Fc 0 pa2 := fH 0 7 hbase.2
    refine hfinish Fc hFcA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v ⟨h1, _⟩; have ⟨q, hq, _⟩ := hFcinv 3 v h1; rw [hT3] at hq; cases hq
    · intro h1; have := cov_ge_of_isMatched_two (F := Fc) (v := u0) 1 2 (by decide) ((hpa0_eq_u h1) ▸ hm11) hm20; omega
    · intro h1; have := cov_ge_of_isMatched_two (F := Fc) (v := u1) 0 2 (by decide) hm03 ((hpa1_eq_u h1) ▸ hm24); omega
    · intro h1; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide) ((hpa2_eq_u h1) ▸ hm07) hm16; omega
    · intro h2; exact ⟨cov_ge_of_isMatched_one 2 hm20, λ w hw ↦ cov_ge_of_isMatched_one 1 ((hpa0_eq w h2 hw) ▸ hm11)⟩
    · intro h2; exact ⟨cov_ge_of_isMatched_one 0 hm03, λ w hw ↦ cov_ge_of_isMatched_one 2 ((hpa1_eq w h2 hw) ▸ hm24)⟩
    · intro h2; exact ⟨cov_ge_of_isMatched_one 1 hm16, λ w hw ↦ cov_ge_of_isMatched_one 0 ((hpa2_eq w h2 hw) ▸ hm07)⟩
    · intro x hx; obtain ⟨c, rfl, hhit⟩ := hx3_ok x hx; exact cov_ge_of_isMatched_one c (fH c 9 hhit)
  cases hx3 : x3Opt with
  | none =>
    exact hfinish_base false ![false, false, false] u0 u1 u2 u0 hu0 hu1 hu2 (λ h ↦ by cases h)
      (λ i hi ↦ by fin_cases i <;> simp at hi)
      type2C_Tnone chk_t2c_none.1 rfl chk_t2c_none.2 (λ _ h ↦ by rw [hx3] at h; cases h)
  | some x3 =>
    have hx3A : x3 ∈ A 3 := (hx3_spec x3 hx3).1
    by_cases h1ge2 : 2 ≤ #(A 1)
    · cases hw1 : w1Opt with
      | none =>
        have h1' : 2 ≤ (A (1 : Ix 3).castSucc).card := h1ge2
        dsimp only [w1Opt, secOpt] at hw1; rw [dif_pos h1'] at hw1; cases hw1
      | some w1 =>
        have ⟨hw1A, hw1ne, _⟩ := hsec_spec 1 u1 hu1 w1 hw1
        exact hfinish_base true ![false, true, false] u0 w1 u2 x3 hu0 hw1A hu2 (λ _ ↦ hx3A)
          (λ i hi ↦ by fin_cases i <;> simp at hi; exact hw1ne.symm)
          type2C_Tw1 chk_t2c_w1.1 rfl chk_t2c_w1.2.1 (λ x hx ↦ by rw [hx3] at hx; injection hx with h; exact ⟨0, h.symm, chk_t2c_w1.2.2⟩)
    by_cases h2ge2 : 2 ≤ #(A 2)
    · cases hw2 : w2Opt with
      | none =>
        have h2' : 2 ≤ (A (2 : Ix 3).castSucc).card := h2ge2
        dsimp only [w2Opt, secOpt] at hw2; rw [dif_pos h2'] at hw2; cases hw2
      | some w2 =>
        have ⟨hw2A, hw2ne, _⟩ := hsec_spec 2 u2 hu2 w2 hw2
        exact hfinish_base true ![false, false, true] u0 u1 w2 x3 hu0 hu1 hw2A (λ _ ↦ hx3A)
          (λ i hi ↦ by fin_cases i <;> simp at hi; exact hw2ne.symm)
          type2C_Tw2 chk_t2c_w2.1 rfl chk_t2c_w2.2.1 (λ x hx ↦ by rw [hx3] at hx; injection hx with h; exact ⟨1, h.symm, chk_t2c_w2.2.2⟩)
    by_cases h0ge2 : 2 ≤ #(A 0)
    · cases hw0 : w0Opt with
      | none =>
        have h0' : 2 ≤ (A (0 : Ix 3).castSucc).card := h0ge2
        dsimp only [w0Opt, secOpt] at hw0; rw [dif_pos h0'] at hw0; cases hw0
      | some w0 =>
        have ⟨hw0A, hw0ne, _⟩ := hsec_spec 0 u0 hu0 w0 hw0
        exact hfinish_base true ![true, false, false] w0 u1 u2 x3 hw0A hu1 hu2 (λ _ ↦ hx3A)
          (λ i hi ↦ by fin_cases i <;> simp at hi; exact hw0ne.symm)
          type2C_Tw0 chk_t2c_w0.1 rfl chk_t2c_w0.2.1 (λ x hx ↦ by rw [hx3] at hx; injection hx with h; exact ⟨2, h.symm, chk_t2c_w0.2.2⟩)
    · -- Here |A 0| = |A 1| = |A 2| = 1!
      have hW0 : ∀ i : Ix 3, (![false, false, false] : Ix 3 → Bool) i = true →
          mkVC u0 u1 u2 x3 ⟨3 * i.1, by omega⟩ ≠ mkVC u0 u1 u2 x3 ⟨3 * i.1 + 2, by omega⟩ :=
        λ i hi ↦ by fin_cases i <;> simp at hi
      by_cases hz3 : #Z = 3
      · have ⟨Fc, hFcA, fH, hFcinv⟩ := type2_mkFc B A hiB true ![false, false, false] (mkVC u0 u1 u2 x3)
          (hmkVC_A u0 u1 u2 x3 true hu0 hu1 hu2 (λ _ ↦ hx3A)) hW0 type2C_T111_z3 chk_t2c_111_z3.1
        refine hfinish Fc hFcA ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        · intro v ⟨h1, _⟩; have ⟨q, hq, _⟩ := hFcinv 3 v h1; cases hq
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u0) 1 2 (by decide)
            (fH 1 0 chk_t2c_111_z3.2.1) (fH 2 0 chk_t2c_111_z3.2.2.1); omega
        · intro _; have h1 : 1 ≤ cov Fc u1 := cov_ge_of_isMatched_one 2 (fH 2 3 chk_t2c_111_z3.2.2.2.1)
          have h2 : 1 ≤ cov FZ u1 := cov_ge_of_isMatched_one 3 (hFZ_z3 hz3).2; omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide)
            (fH 0 6 chk_t2c_111_z3.2.2.2.2.1) (fH 1 6 chk_t2c_111_z3.2.2.2.2.2.1); omega
        · intro x hx; rw [hx3] at hx; injection hx with h; subst h
          exact cov_ge_of_isMatched_one 0 (fH 0 9 chk_t2c_111_z3.2.2.2.2.2.2)
      by_cases hz4 : #Z = 4
      · have ⟨Fc, hFcA, fH, hFcinv⟩ := type2_mkFc B A hiB true ![false, false, false] (mkVC u0 u1 u2 x3)
          (hmkVC_A u0 u1 u2 x3 true hu0 hu1 hu2 (λ _ ↦ hx3A)) hW0 type2C_T111_z4 chk_t2c_111_z4.1
        refine hfinish Fc hFcA ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        · intro v ⟨h1, _⟩; have ⟨q, hq, _⟩ := hFcinv 3 v h1; cases hq
        · intro _; have h1 : 1 ≤ cov Fc u0 := cov_ge_of_isMatched_one 2 (fH 2 0 chk_t2c_111_z4.2.1)
          have h2 : 1 ≤ cov FZ u0 := cov_ge_of_isMatched_one 3 (hFZ_z4 hz4); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u1) 0 2 (by decide)
            (fH 0 3 chk_t2c_111_z4.2.2.1) (fH 2 3 chk_t2c_111_z4.2.2.2.1); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide)
            (fH 0 6 chk_t2c_111_z4.2.2.2.2.1) (fH 1 6 chk_t2c_111_z4.2.2.2.2.2.1); omega
        · intro x hx; rw [hx3] at hx; injection hx with h; subst h
          exact cov_ge_of_isMatched_one 1 (fH 1 9 chk_t2c_111_z4.2.2.2.2.2.2)
      · have ⟨Fc, hFcA, fH, hFcinv⟩ := type2_mkFc B A hiB true ![false, false, false] (mkVC u0 u1 u2 x3)
          (hmkVC_A u0 u1 u2 x3 true hu0 hu1 hu2 (λ _ ↦ hx3A)) hW0 type2C_T111_ot chk_t2c_111_ot.1
        refine hfinish Fc hFcA ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
        · intro v ⟨h1, h2⟩
          have ⟨q, hq, hv'⟩ := hFcinv 3 v h1
          have hqeq : q = (3, 6) := by
            have h3 : type2C_T111_ot 3 = [(3, 6)] := rfl
            rw [h3, List.mem_singleton] at hq; exact hq
          subst hqeq; dsimp only [mkVC] at hv'
          rcases hv' with hv' | hv'
          · rw [hv'] at h2
            rcases hFZ_M3 u1 (hAZ 1 u1 hu1) h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact hA_notC 1 u1 hu1 (by simp [C, h])
            · exact hz4 h
            · exact hz3 h
          · rw [hv'] at h2
            rcases hFZ_M3 u2 (hAZ 2 u2 hu2) h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact hA_notC 2 u2 hu2 (by simp [C, h])
            · exact hz4 h
            · exact hz3 h
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u0) 1 2 (by decide)
            (fH 1 0 chk_t2c_111_ot.2.1) (fH 2 0 chk_t2c_111_ot.2.2.1); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u1) 2 3 (by decide)
            (fH 2 3 chk_t2c_111_ot.2.2.2.1) (fH 3 3 chk_t2c_111_ot.2.2.2.2.1); omega
        · intro _; have := cov_ge_of_isMatched_two (F := Fc) (v := u2) 0 1 (by decide)
            (fH 0 6 chk_t2c_111_ot.2.2.2.2.2.1) (fH 1 6 chk_t2c_111_ot.2.2.2.2.2.2.1); omega
        · intro x hx; rw [hx3] at hx; injection hx with h; subst h
          exact cov_ge_of_isMatched_one 0 (fH 0 9 chk_t2c_111_ot.2.2.2.2.2.2.2)

private def type1_blk (a : Ix 16) : Ix 5 :=
  if h : a.1 < 12 then ⟨a.1 % 4, by omega⟩ else 4

private def type1_ne (k : ℕ) (a b : Ix 16) : Bool :=
  if a.1 < 12 + k ∧ b.1 < 12 + k then
    if type1_blk a != type1_blk b then true
    else if type1_blk a == 4 then a != b
    else ((a.1 / 4 == 1) && (b.1 / 4 != 1)) || ((b.1 / 4 == 1) && (a.1 / 4 != 1))
  else false

private def type1_good (k : ℕ) (a b : Ix 16) : Bool :=
  (a.1 < 12 + k && b.1 < 12 + k) && ((type1_blk a != type1_blk b) || (type1_blk a == 4))

private def type1_avoids (k : ℕ) (c : Ix 4) (a : Ix 16) : Bool :=
  (a.1 < 12 + k) && ((type1_blk a).1 != c.1)

private def prev4 : Ix 4 → Ix 4 := ![3, 0, 1, 2]

private def type1_T3 : Ix 4 → List (Ix 16 × Ix 16) :=
  ![ [(1, 10), (5, 3), (13, 14), (12, 7)],
     [(2, 11), (4, 6), (12, 14), (13, 0)],
     [(3, 8), (7, 5), (12, 13), (14, 1)],
     [(0, 9), (12, 2), (13, 6), (14, 4)] ]

private def type1_Tcore : Ix 4 → List (Ix 16 × Ix 16) :=
  ![ [(1, 10), (5, 6)], [(2, 11), (6, 7)], [(3, 8), (7, 4)], [(0, 9), (4, 5)] ]

private def type1_Tz1 : Ix 4 → List (Ix 16 × Ix 16) :=
  ![ [(12, 3)], [(12, 0)], [(12, 1)], [(12, 2)] ]

private def type1_Tz2 : Ix 4 → List (Ix 16 × Ix 16) :=
  ![ [(12, 13)], [(12, 0), (13, 4)], [(12, 1), (13, 5)], [(12, 2), (13, 6)] ]

private def type1_Tz4 : Ix 4 → List (Ix 16 × Ix 16) :=
  ![ [(12, 13), (14, 3), (15, 7)], [(14, 15), (12, 0), (13, 4)], [(12, 14), (13, 1), (15, 5)], [(13, 15), (12, 2), (14, 6)] ]

private lemma chk_t1_T3 : checkIdxTable (type1_ne 3) (type1_good 3) (type1_avoids 3) type1_T3 = true := by decide
private lemma chk_t1_Tcore : checkIdxTable (type1_ne 0) (type1_good 0) (type1_avoids 0) type1_Tcore = true := by decide
private lemma chk_t1_Tz1 : checkIdxTable (type1_ne 1) (type1_good 1) (type1_avoids 1) type1_Tz1 = true := by decide
private lemma chk_t1_Tz2 : checkIdxTable (type1_ne 2) (type1_good 2) (type1_avoids 2) type1_Tz2 = true := by decide
private lemma chk_t1_Tz4 : checkIdxTable (type1_ne 4) (type1_good 4) (type1_avoids 4) type1_Tz4 = true := by decide

private def type1_covZ (k : ℕ) (T : Ix 4 → List (Ix 16 × Ix 16)) : Bool :=
  (fins 4).all (λ r ↦ !(r.1 < k) ||
    (fins 4).all (λ c ↦ (T c).any (λ q ↦ q.1.1 == 12 + r.1 || q.2.1 == 12 + r.1)))

private def type1_hitZ (k : ℕ) (T : Ix 4 → List (Ix 16 × Ix 16)) : Bool :=
  (fins 4).all (λ c ↦ (T c).all (λ q ↦ (12 ≤ q.1.1 && q.1.1 < 12 + k) || (12 ≤ q.2.1 && q.2.1 < 12 + k)))

private def type1_outZ (k : ℕ) (T : Ix 4 → List (Ix 16 × Ix 16)) : Bool :=
  (fins 4).all (λ c ↦ (T c).all (λ q ↦
    ((12 ≤ q.1.1 && q.1.1 < 12 + k) || (q.1.1 < 12 && q.1.1 % 4 == (prev4 c).1)) &&
    ((12 ≤ q.2.1 && q.2.1 < 12 + k) || (q.2.1 < 12 && q.2.1 % 4 == (prev4 c).1))))

private lemma chk_t1_z1_aux : type1_covZ 1 type1_Tz1 = true ∧ type1_hitZ 1 type1_Tz1 = true ∧ type1_outZ 1 type1_Tz1 = true := by decide
private lemma chk_t1_z2_aux : type1_covZ 2 type1_Tz2 = true ∧ type1_hitZ 2 type1_Tz2 = true ∧ type1_outZ 2 type1_Tz2 = true := by decide
private lemma chk_t1_z4_aux : type1_covZ 4 type1_Tz4 = true ∧ type1_hitZ 4 type1_Tz4 = true ∧ type1_outZ 4 type1_Tz4 = true := by decide

private def idxHit (T : Ix 4 → List (Ix 16 × Ix 16)) (c : Ix 4) (a : Ix 16) : Bool :=
  (T c).any (λ p ↦ (p.1 == a) || (p.2 == a))

private lemma chk_t1_T3_hits :
    (fins 4).all (λ c ↦ idxHit type1_T3 c 12 && idxHit type1_T3 c 13 && idxHit type1_T3 c 14) = true ∧
    (idxHit type1_T3 1 0 && idxHit type1_T3 3 0 && idxHit type1_T3 1 4 && idxHit type1_T3 3 4 &&
     idxHit type1_T3 0 1 && idxHit type1_T3 2 1 && idxHit type1_T3 0 5 && idxHit type1_T3 2 5 &&
     idxHit type1_T3 1 2 && idxHit type1_T3 3 2 && idxHit type1_T3 1 6 && idxHit type1_T3 3 6 &&
     idxHit type1_T3 0 3 && idxHit type1_T3 2 3 && idxHit type1_T3 0 7 && idxHit type1_T3 2 7 &&
     idxHit type1_T3 2 8 && idxHit type1_T3 3 9 && idxHit type1_T3 0 10 && idxHit type1_T3 1 11) = true := by decide

private lemma chk_t1_Tcore_hits :
    (fins 4).all (λ c ↦ (type1_Tcore c).all (λ q ↦ q.1.1 < 12 && q.2.1 < 12 &&
      (q.1.1 % 4 != (prev4 c).1) && (q.2.1 % 4 != (prev4 c).1))) = true ∧
    (idxHit type1_Tcore 2 8 && idxHit type1_Tcore 3 0 && idxHit type1_Tcore 2 4 && idxHit type1_Tcore 3 4 &&
     idxHit type1_Tcore 3 9 && idxHit type1_Tcore 0 1 && idxHit type1_Tcore 3 5 && idxHit type1_Tcore 0 5 &&
     idxHit type1_Tcore 0 10 && idxHit type1_Tcore 1 2 && idxHit type1_Tcore 0 6 && idxHit type1_Tcore 1 6 &&
     idxHit type1_Tcore 1 11 && idxHit type1_Tcore 2 3 && idxHit type1_Tcore 1 7 && idxHit type1_Tcore 2 7) = true := by decide

/-- **Type I (`K_4` 4-Star at `v0`, `m = 4`)**. -/
lemma solve_K4_type1 {n : ℕ} (B : B4 n)
    (injB : Inj B)
    (hB3 : Large B)
    (lin : Thin B)
    (v0 : Ix n) (hv0 : ∀ i : Ix 4, v0 ∈ B i) :
    ∃ F : MatchFamily (Ω.image B) B,
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ((Ω.image B).filter (λ X ↦ v ∈ X)), (#X - 1)) + cov F v := by
  let ℋ := Ω.image B
  let A : B4 n := λ i ↦ (B i).erase v0
  have hAi_card : ∀ i, #(A i) + 1 = #(B i) := λ i ↦ card_erase_add_one (hv0 i)
  have hAi_ge2 : ∀ i, 2 ≤ #(A i) := λ i ↦ by have := hB3 i; have := hAi_card i; omega
  have hiB : ∀ i : Ix 4, ∀ x ∈ A i, x ∈ B i ∧ ∀ j : Ix 4, j ≠ i → x ∉ B j := by
    intro i x hx
    have ⟨hxv0, hxBi⟩ := meS.mp hx
    refine ⟨hxBi, λ j hji hxBj ↦ hxv0 ?_⟩
    exact leOne.mp (lin i j hji.symm) x (mb.mpr ⟨hxBi, hxBj⟩) v0 (mb.mpr ⟨hv0 i, hv0 j⟩)
  have hdA : ∀ i j : Ix 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, u ≠ w := by
    intro i j hij u hu w hw heq; subst heq
    exact (hiB i u hu).2 j hij.symm (hiB j u hw).1
  have hnot_in_H_A : ∀ i j : Ix 4, i ≠ j → ∀ u ∈ A i, ∀ w ∈ A j, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ w ∈ X) := by
    intro i j hij u hu w hw X hX ⟨huX, hwX⟩
    obtain ⟨k, _, rfl⟩ := mi.mp hX
    by_cases hki : k = i
    · subst hki; exact (hiB j w hw).2 k hij hwX
    · exact (hiB i u hu).2 k hki huX
  -- Pick u i, w i ∈ A i with u i ≠ w i, and optional 3rd element tOpt i when |A i| = 3
  have hex2 : ∀ i : Ix 4, ∃ a b : Ix n, a ∈ A i ∧ b ∈ A i ∧ a ≠ b :=
    λ i ↦ exists_two_of_card_ge_two (hAi_ge2 i)
  let u : Ix 4 → Ix n := λ i ↦ (hex2 i).choose
  let w : Ix 4 → Ix n := λ i ↦ (hex2 i).choose_spec.choose
  have huA : ∀ i, u i ∈ A i := λ i ↦ (hex2 i).choose_spec.choose_spec.1
  have hwA : ∀ i, w i ∈ A i := λ i ↦ (hex2 i).choose_spec.choose_spec.2.1
  have huw : ∀ i, u i ≠ w i := λ i ↦ (hex2 i).choose_spec.choose_spec.2.2
  let tOpt (i : Ix 4) : Option (Ix n) :=
    if h : #(A i) = 3 then
      some (posC.mp (by
        have h1 : (A i \ {u i, w i}).card + ({u i, w i} : Vs n).card = #(A i) :=
          diffC (insert_subset (huA i) (subOne.mpr (hwA i)))
        rw [card_pair (huw i)] at h1; omega : 0 < (A i \ {u i, w i}).card)).choose
    else none
  have htOpt_spec : ∀ i t, tOpt i = some t → t ∈ A i ∧ t ≠ u i ∧ t ≠ w i ∧ #(A i) = 3 := by
    intro i t ht; dsimp only [tOpt] at ht
    split_ifs at ht with h
    injection ht with heq; subst heq
    have hmem := (posC.mp (by
      have h1 : (A i \ {u i, w i}).card + ({u i, w i} : Vs n).card = #(A i) :=
        diffC (insert_subset (huA i) (subOne.mpr (hwA i)))
      rw [card_pair (huw i)] at h1; omega : 0 < (A i \ {u i, w i}).card)).choose_spec
    have ⟨htA, htnot⟩ := md.mp hmem
    simp only [mI, m1, not_or] at htnot
    exact ⟨htA, htnot.1, htnot.2, h⟩
  have htOpt_uniq : ∀ i x, #(A i) = 3 → x ∈ A i → x ≠ u i → x ≠ w i → tOpt i = some x := by
    intro i x h3 hx hxu hxw; dsimp only [tOpt]; rw [dif_pos h3]; congr 1
    have h1 : (A i \ {u i, w i}).card + ({u i, w i} : Vs n).card = #(A i) :=
      diffC (insert_subset (huA i) (subOne.mpr (hwA i)))
    rw [card_pair (huw i)] at h1
    exact leOne.mp (by omega) _ (posC.mp (by omega)).choose_spec _ (md.mpr ⟨hx, by simp [hxu, hxw]⟩)
  let p : Ix 4 → Ix n := λ i ↦ (tOpt i).getD (u i)
  have hpA : ∀ i, p i ∈ A i := λ i ↦ by
    dsimp only [p]; cases h : tOpt i with
    | none => exact huA i
    | some t => exact (htOpt_spec i t h).1
  have hp_ne_w : ∀ i, p i ≠ w i := λ i ↦ by
    dsimp only [p]; cases h : tOpt i with
    | none => exact huw i
    | some t => exact (htOpt_spec i t h).2.2.1
  have hp_eq_u : ∀ i, #(A i) = 2 → p i = u i := λ i h2 ↦ by
    dsimp only [p, tOpt]; rw [dif_neg (by omega)]; rfl
  have hp_eq_t : ∀ i t, tOpt i = some t → p i = t := λ i t ht ↦ by simp [p, ht]
  let Z : Vs n := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  have hZB : ∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i := by
    intro v hv i; have h := (md.mp hv).2; simp only [mOr, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hfreeZ : ∀ z ∈ Z, ∀ x : Ix n, ∀ X ∈ ℋ, ¬ (z ∈ X ∧ x ∈ X) := by
    intro z hz x X hX ⟨hzX, _⟩; obtain ⟨i, _, rfl⟩ := mi.mp hX; exact hZB z hz i hzX
  have hAZ : ∀ i : Ix 4, ∀ x ∈ A i, x ∉ Z := λ i x hx hZ ↦ hZB x hZ i (hiB i x hx).1
  -- Coverage sufficiency for Type I!
  have cS : ∀ F : MatchFamily ℋ B,
      (∀ v ∈ Z, ∀ c : Ix 4, isMatched F c v) →
      (∀ i : Ix 4, #(A i) = 2 → 2 ≤ cov F (u i) ∧ 2 ≤ cov F (w i)) →
      (∀ i : Ix 4, #(A i) = 3 → 1 ≤ cov F (u i) ∧ 1 ≤ cov F (w i) ∧ 1 ≤ cov F (p i)) →
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1)) + cov F v := by
    intro F hZ' hc2 hc3 v
    rw [sum_deg_four B injB v]
    by_cases hvZ : v ∈ Z
    · have := cov_eq_m_of_forall (hZ' v hvZ); omega
    · by_cases hvv0 : v = v0
      · subst hvv0
        have hsum := sum_le_sum_of_subset (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0)
          (subset_univ ({0, 1} : Finset (Ix 4)))
        rw [sum_pair (by decide), if_pos (hv0 0), if_pos (hv0 1)] at hsum
        have := hB3 0; have := hB3 1; omega
      · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by by_contra h; exact hvZ (md.mpr ⟨iu _, h⟩)
        have hex : ∃ i : Ix 4, v ∈ A i := by
          simp only [mOr] at hvU
          rcases hvU with ((h | h) | h) | h
          · exact ⟨0, meS.mpr ⟨hvv0, h⟩⟩
          · exact ⟨1, meS.mpr ⟨hvv0, h⟩⟩
          · exact ⟨2, meS.mpr ⟨hvv0, h⟩⟩
          · exact ⟨3, meS.mpr ⟨hvv0, h⟩⟩
        have ⟨i, hvA⟩ := hex
        have hs : #(B i) - 1 ≤ ∑ k : Ix 4, if v ∈ B k then #(B k) - 1 else 0 := by
          have := single_le_sum (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0)
            (λ _ _ ↦ Nat.zero_le _) (iu i)
          rwa [if_pos (hiB i v hvA).1] at this
        have hBi := hAi_card i
        have hge2 := hAi_ge2 i
        by_cases h2 : #(A i) = 2
        · have heq : A i = {u i, w i} := by
            apply Eq.symm; apply eq_of_subset_of_card_le
            · exact insert_subset (huA i) (subOne.mpr (hwA i))
            · rw [card_pair (huw i), h2]
          rw [heq] at hvA; simp only [mI, m1] at hvA
          rcases hvA with rfl | rfl
          · have := (hc2 i h2).1; omega
          · have := (hc2 i h2).2; omega
        · by_cases h3 : #(A i) = 3
          · by_cases hvu : v = u i
            · subst hvu; have := (hc3 i h3).1; omega
            · by_cases hvw : v = w i
              · subst hvw; have := (hc3 i h3).2.1; omega
              · have ht := htOpt_uniq i v h3 hvA hvu hvw
                have hpv : p i = v := hp_eq_t i v ht
                have := (hc3 i h3).2.2; rw [hpv] at this; omega
          · omega
  -- Indexed table builder on 16 vertices: u 0..3 (0..3), w 0..3 (4..7), p 0..3 (8..11), zs 0..3 (12..15)
  let mkV (zs : Ix 4 → Ix n) : Ix 16 → Ix n :=
    ![u 0, u 1, u 2, u 3, w 0, w 1, w 2, w 3, p 0, p 1, p 2, p 3, zs 0, zs 1, zs 2, zs 3]
  have vA : ∀ zs (a : Ix 16) (h : a.1 < 12), mkV zs a ∈ A ⟨a.1 % 4, by omega⟩ := by
    intro zs a h; fin_cases a <;> dsimp [mkV] at h ⊢ <;> first | exact huA _ | exact hwA _ | exact hpA _ | omega
  have vZ : ∀ zs (k : ℕ) (hzZ : ∀ r : Ix 4, r.1 < k → zs r ∈ Z) (a : Ix 16),
      12 ≤ a.1 → a.1 < 12 + k → mkV zs a ∈ Z := by
    intro zs k hzZ a h1 h2
    fin_cases a <;> dsimp [mkV] at h1 h2 ⊢ <;> first
      | omega | exact hzZ 0 (by omega) | exact hzZ 1 (by omega) | exact hzZ 2 (by omega) | exact hzZ 3 (by omega)
  have hmkNe : ∀ zs k (hzZ : ∀ r : Ix 4, r.1 < k → zs r ∈ Z)
      (hzne : ∀ r s : Ix 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s),
      ∀ a b : Ix 16, type1_ne k a b = true → mkV zs a ≠ mkV zs b := by
    intro zs k hzZ hzne a b hne
    dsimp only [type1_ne] at hne
    split_ifs at hne with hab hblk h4
    · have hne_blk : type1_blk a ≠ type1_blk b := by simpa using hblk
      by_cases ha : a.1 < 12 <;> by_cases hb : b.1 < 12
      · have h1 := vA zs a ha; have h2 := vA zs b hb
        have hbi : (⟨a.1 % 4, by omega⟩ : Ix 4) ≠ ⟨b.1 % 4, by omega⟩ := λ h ↦
          hne_blk (by dsimp only [type1_blk]; rw [dif_pos ha, dif_pos hb]; exact Fin.ext (by simpa [Fin.ext_iff] using h))
        exact hdA _ _ hbi _ h1 _ h2
      · exact ne_of_notMem_mem Z (hAZ _ _ (vA zs a ha)) (vZ zs k hzZ b (by omega) hab.2)
      · exact ne_of_mem_notMem Z (vZ zs k hzZ a (by omega) hab.1) (hAZ _ _ (vA zs b hb))
      · exfalso; apply hne_blk; dsimp only [type1_blk]; rw [dif_neg ha, dif_neg hb]
    · have ha12 : 12 ≤ a.1 := by
        by_contra hlt; push Not at hlt; dsimp only [type1_blk] at h4; rw [dif_pos hlt] at h4
        have : a.1 % 4 = 4 := by simpa [Fin.ext_iff] using h4
        omega
      have hb12 : 12 ≤ b.1 := by
        have hbeq : type1_blk a = type1_blk b := by simpa using hblk
        rw [hbeq] at h4
        by_contra hlt; push Not at hlt; dsimp only [type1_blk] at h4; rw [dif_pos hlt] at h4
        have : b.1 % 4 = 4 := by simpa [Fin.ext_iff] using h4
        omega
      have habne : a ≠ b := by simpa using hne
      have hmkz : ∀ x : Ix 16, 12 ≤ x.1 → mkV zs x = zs ⟨x.1 - 12, by omega⟩ := by
        intro x hx; fin_cases x <;> dsimp [mkV] at hx ⊢ <;> omega
      rw [hmkz a ha12, hmkz b hb12]
      exact hzne ⟨a.1 - 12, by omega⟩ ⟨b.1 - 12, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (λ h ↦ habne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · have ha12 : a.1 < 12 := by
        by_contra hge; dsimp only [type1_blk] at h4; rw [dif_neg hge] at h4; simp at h4
      have hb12 : b.1 < 12 := by
        have hbeq : type1_blk a = type1_blk b := by simpa using hblk
        rw [hbeq] at h4
        by_contra hge; dsimp only [type1_blk] at h4; rw [dif_neg hge] at h4; simp at h4
      have hmod : a.1 % 4 = b.1 % 4 := by
        have hbeq : type1_blk a = type1_blk b := by simpa using hblk
        dsimp only [type1_blk] at hbeq; rw [dif_pos ha12, dif_pos hb12] at hbeq
        simpa [Fin.ext_iff] using hbeq
      have hdiv : (a.1 / 4 = 1 ∧ b.1 / 4 ≠ 1) ∨ (b.1 / 4 = 1 ∧ a.1 / 4 ≠ 1) := by simpa using hne
      have hmk_div : ∀ x : Ix 16, x.1 < 12 →
          (x.1 / 4 = 0 → mkV zs x = u ⟨x.1 % 4, by omega⟩) ∧
          (x.1 / 4 = 1 → mkV zs x = w ⟨x.1 % 4, by omega⟩) ∧
          (x.1 / 4 = 2 → mkV zs x = p ⟨x.1 % 4, by omega⟩) := by
        intro x hx; fin_cases x <;> dsimp [mkV] at hx ⊢ <;> refine ⟨?_, ?_, ?_⟩ <;> intro hd <;> first | rfl | omega
      have hma := hmk_div a ha12; have hmb := hmk_div b hb12
      have hfeq : (⟨a.1 % 4, by omega⟩ : Ix 4) = ⟨b.1 % 4, by omega⟩ := Fin.ext hmod
      rcases hdiv with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
      · rw [hma.2.1 ha1]
        have : b.1 / 4 = 0 ∨ b.1 / 4 = 2 := by omega
        rcases this with hb0 | hb2
        · rw [hmb.1 hb0, ← hfeq]; exact (huw _).symm
        · rw [hmb.2.2 hb2, ← hfeq]; exact (hp_ne_w _).symm
      · rw [hmb.2.1 hb1]
        have : a.1 / 4 = 0 ∨ a.1 / 4 = 2 := by omega
        rcases this with ha0 | ha2
        · rw [hma.1 ha0, hfeq]; exact huw _
        · rw [hma.2.2 ha2, hfeq]; exact hp_ne_w _
  have hmkGood : ∀ zs k (hzZ : ∀ r : Ix 4, r.1 < k → zs r ∈ Z),
      ∀ a b : Ix 16, type1_good k a b = true → ∀ X ∈ ℋ, ¬ (mkV zs a ∈ X ∧ mkV zs b ∈ X) := by
    intro zs k hzZ a b hg X hX
    simp only [type1_good, andT, orT, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hg
    by_cases ha : a.1 < 12
    · by_cases hb : b.1 < 12
      · have hne_blk : type1_blk a ≠ type1_blk b := by
          rcases hg.2 with h | h
          · exact h
          · dsimp only [type1_blk] at h; rw [dif_pos ha] at h; have := congrArg Fin.val h; dsimp at this; omega
        have hbi : (⟨a.1 % 4, by omega⟩ : Ix 4) ≠ ⟨b.1 % 4, by omega⟩ := λ h ↦
          hne_blk (by dsimp only [type1_blk]; rw [dif_pos ha, dif_pos hb]; exact Fin.ext (by simpa [Fin.ext_iff] using h))
        exact hnot_in_H_A _ _ hbi _ (vA zs a ha) _ (vA zs b hb) X hX
      · intro ⟨h1, h2⟩; exact hfreeZ _ (vZ zs k hzZ b (by omega) hg.1.2) _ X hX ⟨h2, h1⟩
    · exact hfreeZ _ (vZ zs k hzZ a (by omega) hg.1.1) _ X hX
  have hmkAv : ∀ zs k (hzZ : ∀ r : Ix 4, r.1 < k → zs r ∈ Z),
      ∀ c : Ix 4, ∀ a : Ix 16, type1_avoids k c a = true → mkV zs a ∉ B c := by
    intro zs k hzZ c a hav
    simp only [type1_avoids, andT, decide_eq_true_eq, bne_iff_ne] at hav
    by_cases ha : a.1 < 12
    · have hne : c ≠ ⟨a.1 % 4, by omega⟩ := by
        dsimp only [type1_blk] at hav; rw [dif_pos ha] at hav
        intro h; exact hav.2 (congrArg Fin.val h).symm
      exact (hiB _ _ (vA zs a ha)).2 c hne
    · exact hZB _ (vZ zs k hzZ a (by omega) hav.1) c
  -- Special case z = 3 (direct 16-edge mfOfIdx!)
  by_cases hz3 : #Z = 3
  · have ⟨z0, z1, z2, hz01, hz02, hz12, zE⟩ := exists_three_of_card_eq_three hz3
    have z0m : z0 ∈ Z := by rw [zE]; simp
    have z1m : z1 ∈ Z := by rw [zE]; simp
    have z2m : z2 ∈ Z := by rw [zE]; simp
    let zs : Ix 4 → Ix n := ![z0, z1, z2, v0]
    have zM : ∀ r : Ix 4, r.1 < 3 → zs r ∈ Z := by intro r hr; fin_cases r <;> dsimp [zs] at hr ⊢ <;> omega
    have zN : ∀ r s : Ix 4, r.1 < 3 → s.1 < 3 → r ≠ s → zs r ≠ zs s := by
      intro r s hr hs hrs; fin_cases r <;> fin_cases s <;> dsimp [zs] at hr hs ⊢ <;> omega

    let F := mfOfIdx ℋ B (mkV zs) (type1_ne 3) (hmkNe zs 3 zM zN)
      (type1_good 3) (hmkGood zs 3 zM) (type1_avoids 3) (hmkAv zs 3 zM) type1_T3 chk_t1_T3
    have tZ := chk_t1_T3_hits.1
    have tA := chk_t1_T3_hits.2
    simp only [andT] at tA
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mT0, mT1⟩, mT2⟩, mT3⟩, mT4⟩, mT5⟩, mT6⟩, mT7⟩, mT8⟩, mT9⟩, mT10⟩, mT11⟩, mT12⟩, mT13⟩, mT14⟩, mT15⟩, mT16⟩, mT17⟩, mT18⟩, mT19⟩ := tA
    have tM : ∀ c a, idxHit type1_T3 c a = true → isMatched F c (mkV zs a) :=
      λ c a h ↦ isMatched_mfOfIdx_of_any c a h
    refine ⟨F, cS F ?_ ?_ ?_⟩
    · intro v hv c; rw [zE] at hv; simp only [mI, m1] at hv
      have hc := allT.mp tZ c (memFins c)
      simp only [andT] at hc
      rcases hv with rfl | rfl | rfl
      · exact tM c 12 hc.1.1
      · exact tM c 13 hc.1.2
      · exact tM c 14 hc.2
    · intro i _; fin_cases i
      · exact ⟨cov_ge_of_isMatched_two 1 3 (by decide) (tM 1 0 mT0) (tM 3 0 mT1),
               cov_ge_of_isMatched_two 1 3 (by decide) (tM 1 4 mT2) (tM 3 4 mT3)⟩
      · exact ⟨cov_ge_of_isMatched_two 0 2 (by decide) (tM 0 1 mT4) (tM 2 1 mT5),
               cov_ge_of_isMatched_two 0 2 (by decide) (tM 0 5 mT6) (tM 2 5 mT7)⟩
      · exact ⟨cov_ge_of_isMatched_two 1 3 (by decide) (tM 1 2 mT8) (tM 3 2 mT9),
               cov_ge_of_isMatched_two 1 3 (by decide) (tM 1 6 mT10) (tM 3 6 mT11)⟩
      · exact ⟨cov_ge_of_isMatched_two 0 2 (by decide) (tM 0 3 mT12) (tM 2 3 mT13),
               cov_ge_of_isMatched_two 0 2 (by decide) (tM 0 7 mT14) (tM 2 7 mT15)⟩
    · intro i _; fin_cases i
      · exact ⟨cov_ge_of_isMatched_one 3 (tM 3 0 mT1),
               cov_ge_of_isMatched_one 1 (tM 1 4 mT2),
               cov_ge_of_isMatched_one 2 (tM 2 8 mT16)⟩
      · exact ⟨cov_ge_of_isMatched_one 0 (tM 0 1 mT4),
               cov_ge_of_isMatched_one 0 (tM 0 5 mT6),
               cov_ge_of_isMatched_one 3 (tM 3 9 mT17)⟩
      · exact ⟨cov_ge_of_isMatched_one 1 (tM 1 2 mT8),
               cov_ge_of_isMatched_one 1 (tM 1 6 mT10),
               cov_ge_of_isMatched_one 0 (tM 0 10 mT18)⟩
      · exact ⟨cov_ge_of_isMatched_one 2 (tM 2 3 mT13),
               cov_ge_of_isMatched_one 2 (tM 2 7 mT15),
               cov_ge_of_isMatched_one 1 (tM 1 11 mT19)⟩
  -- For all z ≠ 3: build 8-edge Fcore leaving A 3 free in M0, A 0 free in M1, A 1 free in M2, A 2 free in M3!
  let zs0 : Ix 4 → Ix n := λ _ ↦ v0
  let Fcore := mfOfIdx ℋ B (mkV zs0) (type1_ne 0) (hmkNe zs0 0 (by omega) (by omega))
    (type1_good 0) (hmkGood zs0 0 (by omega)) (type1_avoids 0) (hmkAv zs0 0 (by omega)) type1_Tcore chk_t1_Tcore
  have cA := chk_t1_Tcore_hits.2
  simp only [andT] at cA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mC0, mC1⟩, mC2⟩, mC3⟩, mC4⟩, mC5⟩, mC6⟩, mC7⟩, mC8⟩, mC9⟩, mC10⟩, mC11⟩, mC12⟩, mC13⟩, mC14⟩, mC15⟩ := cA
  have cM : ∀ c a, idxHit type1_Tcore c a = true → isMatched Fcore c (mkV zs0 a) :=
    λ c a h ↦ isMatched_mfOfIdx_of_any c a h
  have hcore_notZ : ∀ c, ∀ e ∈ Fcore.M c, ∀ v ∈ e, v ∉ Z := by
    intro c e he v hv
    have hm : isMatched Fcore c v := ⟨e, he, hv⟩
    rw [isMatched_mfOfIdx_iff] at hm
    have ⟨q, hq, hv'⟩ := hm
    have h1 := allT.mp (allT.mp chk_t1_Tcore_hits.1 c (memFins c)) q hq
    simp only [andT, decide_eq_true_eq, bne_iff_ne] at h1
    rcases hv' with rfl | rfl
    · exact hAZ _ _ (vA zs0 q.1 h1.1.1.1)
    · exact hAZ _ _ (vA zs0 q.2 h1.1.1.2)
  have hcore_free : ∀ c : Ix 4, ∀ v ∈ A (prev4 c), ¬ isMatched Fcore c v := by
    intro c v hv hm
    rw [isMatched_mfOfIdx_iff] at hm
    have ⟨q, hq, hv'⟩ := hm
    have h1 := allT.mp (allT.mp chk_t1_Tcore_hits.1 c (memFins c)) q hq
    simp only [andT, decide_eq_true_eq, bne_iff_ne] at h1
    rcases hv' with rfl | rfl
    · exact hdA _ _ (λ h ↦ h1.1.2 (congrArg Fin.val h).symm) _ hv _ (vA zs0 q.1 h1.1.1.1) rfl
    · exact hdA _ _ (λ h ↦ h1.2 (congrArg Fin.val h).symm) _ hv _ (vA zs0 q.2 h1.1.1.2) rfl
  have hcore_c2 : ∀ i : Ix 4, #(A i) = 2 → 2 ≤ cov Fcore (u i) ∧ 2 ≤ cov Fcore (w i) := by
    intro i hi2; fin_cases i
    · exact ⟨cov_ge_of_isMatched_two 2 3 (by decide) (hp_eq_u 0 hi2 ▸ cM 2 8 mC0) (cM 3 0 mC1),
             cov_ge_of_isMatched_two 2 3 (by decide) (cM 2 4 mC2) (cM 3 4 mC3)⟩
    · exact ⟨cov_ge_of_isMatched_two 3 0 (by decide) (hp_eq_u 1 hi2 ▸ cM 3 9 mC4) (cM 0 1 mC5),
             cov_ge_of_isMatched_two 3 0 (by decide) (cM 3 5 mC6) (cM 0 5 mC7)⟩
    · exact ⟨cov_ge_of_isMatched_two 0 1 (by decide) (hp_eq_u 2 hi2 ▸ cM 0 10 mC8) (cM 1 2 mC9),
             cov_ge_of_isMatched_two 0 1 (by decide) (cM 0 6 mC10) (cM 1 6 mC11)⟩
    · exact ⟨cov_ge_of_isMatched_two 1 2 (by decide) (hp_eq_u 3 hi2 ▸ cM 1 11 mC12) (cM 2 3 mC13),
             cov_ge_of_isMatched_two 1 2 (by decide) (cM 1 7 mC14) (cM 2 7 mC15)⟩
  have hcore_c3 : ∀ i : Ix 4, #(A i) = 3 → 1 ≤ cov Fcore (u i) ∧ 1 ≤ cov Fcore (w i) ∧ 1 ≤ cov Fcore (p i) := by
    intro i _; fin_cases i
    · exact ⟨cov_ge_of_isMatched_one 3 (cM 3 0 mC1),
             cov_ge_of_isMatched_one 3 (cM 3 4 mC3),
             cov_ge_of_isMatched_one 2 (cM 2 8 mC0)⟩
    · exact ⟨cov_ge_of_isMatched_one 0 (cM 0 1 mC5),
             cov_ge_of_isMatched_one 0 (cM 0 5 mC7),
             cov_ge_of_isMatched_one 3 (cM 3 9 mC4)⟩
    · exact ⟨cov_ge_of_isMatched_one 1 (cM 1 2 mC9),
             cov_ge_of_isMatched_one 1 (cM 1 6 mC11),
             cov_ge_of_isMatched_one 0 (cM 0 10 mC8)⟩
    · exact ⟨cov_ge_of_isMatched_one 2 (cM 2 3 mC13),
             cov_ge_of_isMatched_one 2 (cM 2 7 mC15),
             cov_ge_of_isMatched_one 1 (cM 1 11 mC12)⟩
  have hcombine : ∀ (FZ : MatchFamily ℋ B),
      (∀ v ∈ Z, ∀ c : Ix 4, isMatched FZ c v) →
      (∀ c, ∀ e ∈ FZ.M c, ∃ x ∈ e, x ∈ Z) →
      (∀ c v, v ∉ Z → isMatched FZ c v → v ∈ A (prev4 c)) →
      ∃ F : MatchFamily ℋ B,
        ∀ v : Ix n, 4 ≤ (∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1)) + cov F v := by
    intro FZ hZ' hhit hout
    have vD : ∀ c v, ¬ (isMatched Fcore c v ∧ isMatched FZ c v) := by
      intro c v ⟨h1, h2⟩
      exact hcore_free c v (hout c v (hcore_notZ c _ h1.choose_spec.1 v h1.choose_spec.2) h2) h1
    have eD : ∀ c₁ c₂, Dj (Fcore.M c₁) (FZ.M c₂) := by
      intro c₁ c₂; rw [dL]; intro e h1 h2
      have ⟨x, hx, hxZ⟩ := hhit c₂ e h2
      exact hcore_notZ c₁ e h1 x hx hxZ
    refine ⟨unionMF Fcore FZ vD eD, cS _ ?_ ?_ ?_⟩
    · intro v hv c; rw [isMatched_unionMF_iff]; exact Or.inr (hZ' v hv c)
    · intro i h2; rw [cov_unionMF, cov_unionMF]; have := hcore_c2 i h2; omega
    · intro i h3; rw [cov_unionMF, cov_unionMF, cov_unionMF]; have := hcore_c3 i h3; omega
  have hcombine_idx : ∀ (k : ℕ) (zs : Ix 4 → Ix n)
      (hzZ : ∀ r : Ix 4, r.1 < k → zs r ∈ Z)
      (hzne : ∀ r s : Ix 4, r.1 < k → s.1 < k → r ≠ s → zs r ≠ zs s)
      (hZsub : ∀ v ∈ Z, ∃ r : Ix 4, r.1 < k ∧ v = zs r)
      (T : Ix 4 → List (Ix 16 × Ix 16))
      (hchk : checkIdxTable (type1_ne k) (type1_good k) (type1_avoids k) T = true)
      (hcovZ : type1_covZ k T = true)
      (hhitB : type1_hitZ k T = true)
      (houtB : type1_outZ k T = true),
      ∃ F : MatchFamily ℋ B,
        ∀ v : Ix n, 4 ≤ (∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1)) + cov F v := by
    intro k zs hzZ hzne hZsub T hchk hcovZ hhitB houtB
    let FZ := mfOfIdx ℋ B (mkV zs) (type1_ne k) (hmkNe zs k hzZ hzne)
      (type1_good k) (hmkGood zs k hzZ) (type1_avoids k) (hmkAv zs k hzZ) T hchk
    refine hcombine FZ ?_ ?_ ?_
    · intro v hv c
      obtain ⟨r, hr, rfl⟩ := hZsub v hv
      have h1 := allT.mp hcovZ r (memFins r)
      simp only [hr, decide_true, Bool.not_true, falseOr] at h1
      have h2 := allT.mp h1 c (memFins c)
      have ⟨q, hq, hqr⟩ := anyT.mp h2
      rw [isMatched_mfOfIdx_iff]
      refine ⟨q, hq, ?_⟩
      simp only [orT, beq_iff_eq] at hqr
      have hz_eq : ∀ a : Ix 16, a.1 = 12 + r.1 → zs r = mkV zs a := by
        intro a ha; fin_cases r <;> fin_cases a <;> dsimp [mkV] at ha ⊢ <;> omega
      rcases hqr with hq1 | hq2
      · exact Or.inl (hz_eq q.1 hq1)
      · exact Or.inr (hz_eq q.2 hq2)
    · exact mfOfIdx_hit_subset Z (λ a ↦ 12 ≤ a.1 && a.1 < 12 + k)
        (λ a ha ↦ by simp only [andT, decide_eq_true_eq] at ha; exact vZ zs k hzZ a ha.1 ha.2) hhitB
    · intro c v hvZ hm
      rw [isMatched_mfOfIdx_iff] at hm
      have ⟨q, hq, hv'⟩ := hm
      dsimp only [type1_outZ] at houtB
      have h1 := allT.mp (allT.mp houtB c (memFins c)) q hq
      simp only [andT, orT, decide_eq_true_eq, beq_iff_eq] at h1
      have hconv : ∀ (a : Ix 16), a.1 < 12 → a.1 % 4 = (prev4 c).1 → mkV zs a ∈ A (prev4 c) := by
        intro a ha hmod
        have hmem := vA zs a ha
        have heq : (⟨a.1 % 4, by omega⟩ : Ix 4) = prev4 c := Fin.ext hmod
        rwa [heq] at hmem
      rcases hv' with rfl | rfl
      · rcases h1.1 with ⟨h12, hk⟩ | ⟨h12, hmod⟩
        · exact (hvZ (vZ zs k hzZ q.1 h12 hk)).elim
        · exact hconv q.1 h12 (by simpa using hmod)
      · rcases h1.2 with ⟨h12, hk⟩ | ⟨h12, hmod⟩
        · exact (hvZ (vZ zs k hzZ q.2 h12 hk)).elim
        · exact hconv q.2 h12 (by simpa using hmod)
  by_cases hz0 : #Z = 0
  · refine hcombine (emptyMF ℋ B) ?_ (by simp [emptyMF]) (λ _ _ _ h ↦ (isMatched_emptyMF _ _ h).elim)
    intro v hv; have := posC.mpr ⟨v, hv⟩; omega
  by_cases hz1 : #Z = 1
  · have ⟨z0, zE⟩ := card_eq_one.mp hz1
    have z0m : z0 ∈ Z := by rw [zE]; simp
    exact hcombine_idx 1 ![z0, v0, v0, v0]
      (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> omega)
      (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only at hr hs <;> omega)
      (λ v hv ↦ by rw [zE, m1] at hv; exact ⟨0, by omega, hv⟩)
      type1_Tz1 chk_t1_Tz1 chk_t1_z1_aux.1 chk_t1_z1_aux.2.1 chk_t1_z1_aux.2.2
  by_cases hz2 : #Z = 2
  · have ⟨z0, z1, hz01, zE⟩ := card_eq_two.mp hz2
    have z0m : z0 ∈ Z := by rw [zE]; simp
    have z1m : z1 ∈ Z := by rw [zE]; simp
    exact hcombine_idx 2 ![z0, z1, v0, v0]
      (λ r hr ↦ by fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr ⊢ <;> omega)
      (λ r s hr hs hrs ↦ by fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, at0, at1, at2, at3] at hr hs ⊢ <;> omega)
      (λ v hv ↦ by rw [zE] at hv; simp only [mI, m1] at hv; rcases hv with rfl | rfl; exact ⟨0, by omega, rfl⟩; exact ⟨1, by omega, rfl⟩)
      type1_Tz2 chk_t1_Tz2 chk_t1_z2_aux.1 chk_t1_z2_aux.2.1 chk_t1_z2_aux.2.2
  by_cases hz4 : #Z = 4
  · have ⟨z0, z1, z2, z3, hz01, hz02, hz03, hz12, hz13, hz23, zE⟩ := exists_four_of_card_eq_four hz4
    have z0m : z0 ∈ Z := by rw [zE]; simp
    have z1m : z1 ∈ Z := by rw [zE]; simp
    have z2m : z2 ∈ Z := by rw [zE]; simp
    have hz3Z : z3 ∈ Z := by rw [zE]; simp
    exact hcombine_idx 4 ![z0, z1, z2, z3]
      (λ r _ ↦ by fin_cases r; exact z0m; exact z1m; exact z2m; exact hz3Z)
      (λ r s _ _ hrs ↦ by fin_cases r <;> fin_cases s <;> simp only <;> first
        | exact (hrs rfl).elim | exact hz01 | exact hz01.symm | exact hz02 | exact hz02.symm | exact hz03 | exact hz03.symm
        | exact hz12 | exact hz12.symm | exact hz13 | exact hz13.symm | exact hz23 | exact hz23.symm)
      (λ v hv ↦ by
        rw [zE] at hv; simp only [mI, m1] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩)
      type1_Tz4 chk_t1_Tz4 chk_t1_z4_aux.1 chk_t1_z4_aux.2.1 chk_t1_z4_aux.2.2
  · have hbig : (#Z % 2 = 1 ∧ 4 ≤ #Z) ∨ (#Z % 2 = 0 ∧ 5 ≤ #Z) := by omega
    let wZ : Ix 4 → Ix n := ![u 3, u 0, u 1, u 2]
    have ⟨FZ, hFZ_cov, hFZ_out, hFZ_hitZ⟩ := circleZFamily ℋ B Z
      (λ X hX ↦ by obtain ⟨i, _, rfl⟩ := mi.mp hX; exact dL.mpr λ v hv ↦ hZB v hv i)
      (λ c ↦ dL.mpr λ v hv ↦ hZB v hv c)
      wZ
      (λ c ↦ by fin_cases c <;> dsimp [wZ] <;> exact hAZ _ _ (huA _))
      (λ c ↦ by fin_cases c <;> dsimp [wZ] <;> exact (hiB _ _ (huA _)).2 _ (by decide))
      hbig
    refine hcombine FZ hFZ_cov hFZ_hitZ ?_
    intro c v hvZ hm
    obtain ⟨_, rfl⟩ := hFZ_out c v hvZ hm
    fin_cases c <;> exact huA _

/-- Unified `K_4` theorem: whenever all 4 large blocks pairwise intersect, an `m = 4` matching
family covers all vertex demands. -/
lemma solve_K4 {n : ℕ} (B : B4 n)
    (injB : Inj B)
    (hB3 : Large B)
    (lin : Thin B)
    (hK4 : ∀ i j, i ≠ j → (B i ∩ B j).Nonempty) :
    ∃ F : MatchFamily (Ω.image B) B,
      ∀ v : Ix n, 4 ≤ (∑ X ∈ ((Ω.image B).filter (λ X ↦ v ∈ X)), (#X - 1)) + cov F v := by
  by_cases h4star : ∃ v0 : Ix n, ∀ i : Ix 4, v0 ∈ B i
  · have ⟨v0, hv0⟩ := h4star
    exact solve_K4_type1 B injB hB3 lin v0 hv0
  · by_cases h3star : ∃ v0 : Ix n, ∃ i j k : Ix 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v0 ∈ B i ∧ v0 ∈ B j ∧ v0 ∈ B k
    · have ⟨v0, i, j, k, hij, hik, hjk, hvi, hvj, hvk⟩ := h3star
      -- Find the unique 4th index l ∉ {i, j, k}
      have hex_l : ∃ l : Ix 4, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
        have hL : ({i, j, k} : Finset (Ix 4)).card < (Ω : Finset (Ix 4)).card := by
          rw [insC (by simp [hij, hik]), card_pair hjk, card_univ, Fintype.card_fin]; omega
        have ⟨l, _, hl⟩ := exists_mem_notMem_of_card_lt_card hL
        simp only [mI, m1, not_or] at hl
        exact ⟨l, hl.1, hl.2.1, hl.2.2⟩
      have ⟨l, hli, hlj, hlk⟩ := hex_l
      have hvl : v0 ∉ B l := by
        intro hmem; apply h4star; refine ⟨v0, λ t ↦ ?_⟩
        have hcov : ({i, j, k, l} : Finset (Ix 4)) = Ω := by
          apply eq_of_subset_of_card_le (subset_univ _)
          rw [insC (by simp [hij, hik, hli.symm]),
              insC (by simp [hjk, hlj.symm]),
              card_pair hlk.symm, card_univ, Fintype.card_fin]
        have ht : t ∈ ({i, j, k, l} : Finset (Ix 4)) := hcov ▸ iu t
        simp only [mI, m1] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      -- Permute Fin 4 via e : Fin 4 ≃ Fin 4 sending 0↦i, 1↦j, 2↦k, 3↦l
      let f : Ix 4 → Ix 4 := ![i, j, k, l]
      have hfinj : Inj f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;> first
          | rfl | exact (hij hab).elim | exact (hij hab.symm).elim
          | exact (hik hab).elim | exact (hik hab.symm).elim | exact (hjk hab).elim | exact (hjk hab.symm).elim
          | exact (hli hab).elim | exact (hli hab.symm).elim | exact (hlj hab).elim | exact (hlj hab.symm).elim
          | exact (hlk hab).elim | exact (hlk hab.symm).elim
      let e : Ix 4 ≃ Ix 4 := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
      let B' : B4 n := B ∘ e
      have hB'inj : Inj B' := injB.comp e.injective
      have hB'img : Ω.image B' = Ω.image B := by
        ext X; simp only [mi, iu, true_and, B', Function.comp_apply]
        exact ⟨λ ⟨a, ha⟩ ↦ ⟨e a, ha⟩, λ ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩⟩
      have ⟨p0, hp0⟩ := hK4 (e 0) (e 3) (λ h ↦ by have := e.injective h; omega)
      have ⟨p1, hp1⟩ := hK4 (e 1) (e 3) (λ h ↦ by have := e.injective h; omega)
      have ⟨p2, hp2⟩ := hK4 (e 2) (e 3) (λ h ↦ by have := e.injective h; omega)
      have he_app : ∀ a, e a = f a := λ a ↦ Equiv.ofBijective_apply _ _ a
      have ⟨F', hF'⟩ := solve_K4_type2 B' hB'inj (λ a ↦ hB3 (e a))
        (λ a b hab ↦ lin (e a) (e b) (λ h ↦ hab (e.injective h)))
        v0 p0 p1 p2
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvi)
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvj)
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvk)
        (by dsimp only [B', Function.comp_apply]; rw [he_app]; exact hvl) hp0 hp1 hp2
      -- Transport MatchFamily along e.symm
      let F : MatchFamily (Ω.image B) B := {
        M := λ c ↦ F'.M (e.symm c)
        card_two := λ c ↦ F'.card_two (e.symm c)
        not_sub := λ c he e' X hX ↦ F'.not_sub (e.symm c) he e' X (hB'img.symm ▸ hX)
        avoids := λ c e' he' ↦ by
          have := F'.avoids (e.symm c) e' he'
          simpa [B'] using this
        is_match := λ c ↦ F'.is_match (e.symm c)
        edge_disj := λ c₁ c₂ hne ↦ F'.edge_disj (e.symm c₁) (e.symm c₂) (λ h ↦ hne (e.symm.injective h))
      }
      have hcov_eq : ∀ v, cov F v = cov F' v := λ v ↦ by
        unfold cov
        refine card_bij (λ c _ ↦ e.symm c) ?_ ?_ ?_
        · intro c hc; rw [mf] at hc ⊢; exact ⟨iu _, hc.2⟩
        · intro c₁ _ c₂ _ h; exact e.symm.injective h
        · intro c' hc'; rw [mf] at hc'; exact ⟨e c', mf.mpr ⟨iu _, by simpa [F, isMatched] using hc'.2⟩, by simp⟩
      refine ⟨F, λ v ↦ ?_⟩
      have h := hF' v
      rw [← hcov_eq v] at h
      rw [hB'img] at h
      exact h
    · -- No 3 blocks share a vertex: Type III!
      have ⟨p01, hp01⟩ := hK4 0 1 (by decide)
      have ⟨p02, hp02⟩ := hK4 0 2 (by decide)
      have ⟨p03, hp03⟩ := hK4 0 3 (by decide)
      have ⟨p12, hp12⟩ := hK4 1 2 (by decide)
      have ⟨p13, hp13⟩ := hK4 1 3 (by decide)
      have ⟨p23, hp23⟩ := hK4 2 3 (by decide)
      exact solve_K4_type3 B injB hB3 lin p01 p02 p03 p12 p13 p23 hp01 hp02 hp03 hp12 hp13 hp23
        (λ v h ↦ h3star ⟨v, h⟩)

end K4Type2And1

end E19H2Proof


namespace E19H2Proof

open Finset
open scoped Classical Finset
open _root_ renaming Disjoint → Dj

section DisjointPairM3

/-- Match every vertex of `U` into free vertices of `P` in color `c`, preserving all other colors
and leaving a precise count of remaining free vertices in `P`. -/
lemma matchInto {n m : ℕ} {ℋ : Sys n} {S : Ix m → Vs n}
    (F : MatchFamily ℋ S) (c : Ix m) (U P : Vs n)
    (hUP : Dj U P)
    (hnotB : ∀ u ∈ U, ∀ v ∈ P, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c)
    (hPS : ∀ v ∈ P, v ∉ S c)
    (hUF : ∀ u ∈ U, ¬ isMatched F c u)
    (hnew : ∀ u ∈ U, ∀ v ∈ P, ∀ c' : Ix m, ({u, v} : Vs n) ∉ F.M c')
    (hcard : #U ≤ (P.filter (λ v ↦ ¬ isMatched F c v)).card) :
    ∃ F' : MatchFamily ℋ S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ u ∈ U, isMatched F' c u) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ P) ∧
      (∀ c' e, e ∈ F'.M c' → e ∈ F.M c' ∨ (c' = c ∧ ∃ u ∈ U, ∃ v ∈ P, e = {u, v})) ∧
      (P.filter (λ v ↦ ¬ isMatched F' c v)).card + #U =
        (P.filter (λ v ↦ ¬ isMatched F c v)).card := by
  induction U using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨F, λ _ _ h ↦ h, by simp, λ _ _ _ ↦ Iff.rfl, λ _ h ↦ Or.inl h,
      λ _ _ h ↦ Or.inl h, by simp⟩
  | @insert a U ha ih =>
    have haU := mem_insert_self a U
    rw [insC ha] at hcard ⊢
    have ⟨b, hb⟩ := posC.mp (by omega : 0 < (P.filter (λ v ↦ ¬ isMatched F c v)).card)
    have ⟨hbP, hbF⟩ := mf.mp hb
    rw [dL] at hUP
    let F1 := addEdge F c a b (by grind) (hnotB a haU b hbP) (hUS a haU) (hPS b hbP) (hUF a haU) hbF (hnew a haU b hbP)
    have hI c' x : isMatched F1 c' x ↔ _ := isMatched_addEdge_iff ..
    have hM c' e : e ∈ F1.M c' ↔ e ∈ F.M c' ∨ c' = c ∧ e = {a, b} := by grind [addEdge]
    have hPfilt : P.filter (λ v ↦ ¬ isMatched F1 c v) = (P.filter (λ v ↦ ¬ isMatched F c v)).erase b := by
      grind
    have hr := card_erase_of_mem hb
    rw [← hPfilt] at hr
    have ⟨F', h1, h2, h3, h4, h5, h6⟩ := ih F1 (dL.2 (by grind)) (by grind) (by grind) (by grind)
      (λ u hu v hv c' h ↦ by
        have : u ∈ ({u, v} : Finset _) := by simp
        grind) (by omega)
    refine ⟨F', by grind, by grind, by grind, by grind, λ c' e he ↦ ?_, by omega⟩
    have := h5 c' e he
    grind

/-- Match `U` into `P₁` first, then `P₂` in color `c`. If any vertex of `P₁` remains unmatched
in color `c`, then `P₂` was completely untouched! -/
lemma matchIntoTwo {n m : ℕ} {ℋ : Sys n} {S : Ix m → Vs n}
    (F : MatchFamily ℋ S) (c : Ix m) (U P₁ P₂ : Vs n)
    (hUP1 : Dj U P₁) (hUP2 : Dj U P₂) (hP12 : Dj P₁ P₂)
    (hnotB1 : ∀ u ∈ U, ∀ v ∈ P₁, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ v ∈ X))
    (hnotB2 : ∀ u ∈ U, ∀ v ∈ P₂, ∀ X ∈ ℋ, ¬ (u ∈ X ∧ v ∈ X))
    (hUS : ∀ u ∈ U, u ∉ S c) (hP1S : ∀ v ∈ P₁, v ∉ S c) (hP2S : ∀ v ∈ P₂, v ∉ S c)
    (hUF : ∀ u ∈ U, ¬ isMatched F c u)
    (hnew1 : ∀ u ∈ U, ∀ v ∈ P₁, ∀ c' : Ix m, ({u, v} : Vs n) ∉ F.M c')
    (hnew2 : ∀ u ∈ U, ∀ v ∈ P₂, ∀ c' : Ix m, ({u, v} : Vs n) ∉ F.M c')
    (hcard : #U ≤ (P₁.filter (λ v ↦ ¬ isMatched F c v)).card +
                      (P₂.filter (λ v ↦ ¬ isMatched F c v)).card) :
    ∃ F' : MatchFamily ℋ S,
      (∀ c' v, isMatched F c' v → isMatched F' c' v) ∧
      (∀ u ∈ U, isMatched F' c u) ∧
      (∀ c' v, c' ≠ c → (isMatched F' c' v ↔ isMatched F c' v)) ∧
      (∀ v, isMatched F' c v → isMatched F c v ∨ v ∈ U ∨ v ∈ P₁ ∨ v ∈ P₂) ∧
      (∀ c' e, e ∈ F'.M c' → e ∈ F.M c' ∨ (c' = c ∧ ∃ u ∈ U, ∃ v ∈ P₁ ∪ P₂, e = {u, v})) ∧
      ((∃ v ∈ P₁, ¬ isMatched F' c v) → ∀ w ∈ P₂, isMatched F' c w ↔ isMatched F c w) ∧
      ((∀ v ∈ P₁, ¬ isMatched F' c v) → P₁.Nonempty → U = ∅) := by
  let k := min #U (P₁.filter (λ v ↦ ¬ isMatched F c v)).card
  have ⟨U₁, hU₁sub, hU₁card⟩ := exists_subset_card_eq (Nat.min_le_left #U (P₁.filter (λ v ↦ ¬ isMatched F c v)).card)
  let U₂ := U \ U₁
  have hU₂sub : U₂ ⊆ U := sdiff_subset
  have hU₁₂disj : Dj U₁ U₂ := disjoint_sdiff_self_right
  have hUcard : #U₁ + #U₂ = #U := by
    rw [add_comm]; exact diffC hU₁sub
  have ⟨F₁, h1mono, h1cov, h1other, h1only, h1edges, h1rem⟩ := matchInto F c U₁ P₁
    (disjoint_of_subset_left hU₁sub hUP1)
    (λ u hu ↦ hnotB1 u (hU₁sub hu))
    (λ u hu ↦ hUS u (hU₁sub hu)) hP1S
    (λ u hu ↦ hUF u (hU₁sub hu))
    (λ u hu ↦ hnew1 u (hU₁sub hu))
    (by rw [hU₁card]; exact Nat.min_le_right _ _)
  have hP2_same : ∀ v ∈ P₂, isMatched F₁ c v ↔ isMatched F c v := by
    intro v hv
    constructor
    · intro hm
      rcases h1only v hm with h | hU1 | hP1
      · exact h
      · exact (dL.mp hUP2 (hU₁sub hU1) hv).elim
      · exact (dL.mp hP12 hP1 hv).elim
    · exact h1mono c v
  have hP2_filt : P₂.filter (λ v ↦ ¬ isMatched F₁ c v) = P₂.filter (λ v ↦ ¬ isMatched F c v) := by
    ext v; simp only [mf]
    exact ⟨λ ⟨hv, h⟩ ↦ ⟨hv, λ hm ↦ h ((hP2_same v hv).mpr hm)⟩,
           λ ⟨hv, h⟩ ↦ ⟨hv, λ hm ↦ h ((hP2_same v hv).mp hm)⟩⟩
  have hU2_card : #U₂ ≤ (P₂.filter (λ v ↦ ¬ isMatched F₁ c v)).card := by
    rw [hP2_filt]
    omega
  have ⟨F₂, h2mono, h2cov, h2other, h2only, h2edges, _⟩ := matchInto F₁ c U₂ P₂
    (disjoint_of_subset_left hU₂sub hUP2)
    (λ u hu ↦ hnotB2 u (hU₂sub hu))
    (λ u hu ↦ hUS u (hU₂sub hu)) hP2S
    (λ u hu hm ↦ by
      rcases h1only u hm with hF | hU1 | hP1
      · exact hUF u (hU₂sub hu) hF
      · exact dL.mp hU₁₂disj hU1 hu
      · exact dL.mp hUP1 (hU₂sub hu) hP1)
    (λ u hu v hv c' hmem ↦ by
      rcases h1edges c' _ hmem with hF | ⟨_, u', hu', v', hv', heq⟩
      · exact hnew2 u (hU₂sub hu) v hv c' hF
      · rw [pair_ne_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact dL.mp hU₁₂disj hu' hu
        · exact dL.mp hUP1 (hU₂sub hu) hv')
    hU2_card
  have hP1_same : ∀ v ∈ P₁, isMatched F₂ c v ↔ isMatched F₁ c v := by
    intro v hv
    constructor
    · intro hm
      rcases h2only v hm with h | hU2 | hP2
      · exact h
      · exact (dL.mp hUP1 (hU₂sub hU2) hv).elim
      · exact (dL.mp hP12 hv hP2).elim
    · exact h2mono c v
  refine ⟨F₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' v hm; exact h2mono c' v (h1mono c' v hm)
  · intro u hu
    by_cases hu1 : u ∈ U₁
    · exact h2mono c u (h1cov u hu1)
    · exact h2cov u (md.mpr ⟨hu, hu1⟩)
  · intro c' v hc'; rw [h2other c' v hc', h1other c' v hc']
  · intro v hv
    rcases h2only v hv with h1 | hU2 | hP2
    · rcases h1only v h1 with hF | hU1 | hP1
      · exact Or.inl hF
      · exact Or.inr (Or.inl (hU₁sub hU1))
      · exact Or.inr (Or.inr (Or.inl hP1))
    · exact Or.inr (Or.inl (hU₂sub hU2))
    · exact Or.inr (Or.inr (Or.inr hP2))
  · intro c' e he
    rcases h2edges c' e he with h1 | ⟨rfl, u, hu, v, hv, rfl⟩
    · rcases h1edges c' e h1 with hF | ⟨rfl, u, hu, v, hv, rfl⟩
      · exact Or.inl hF
      · exact Or.inr ⟨rfl, u, hU₁sub hu, v, inL _ hv, rfl⟩
    · exact Or.inr ⟨rfl, u, hU₂sub hu, v, inR _ hv, rfl⟩
  · rintro ⟨v, hvP1, hvfree⟩ w hwP2
    have hvfree1 : ¬ isMatched F₁ c v := λ hm ↦ hvfree (h2mono c v hm)
    have hpos : 0 < (P₁.filter (λ x ↦ ¬ isMatched F₁ c x)).card :=
      posC.mpr ⟨v, mf.mpr ⟨hvP1, hvfree1⟩⟩
    have hU2_empty : U₂ = ∅ := by
      have : #U₁ = #U := by omega
      exact card_eq_zero.mp (by omega)
    constructor
    · intro hm
      rcases h2only w hm with h1 | hU2 | hP2
      · exact (hP2_same w hwP2).mp h1
      · rw [hU2_empty] at hU2; exact (outZero w hU2).elim
      · -- Wait: `h2only` can give `w ∈ P₂`, so inspect edges of `F₂` directly!
        have ⟨e, he, hwe⟩ := hm
        rcases h2edges c e he with h1 | ⟨_, u, hu, _, _, _⟩
        · exact (hP2_same w hwP2).mp ⟨e, h1, hwe⟩
        · rw [hU2_empty] at hu; exact (outZero u hu).elim
    · exact λ hm ↦ h2mono c w (h1mono c w hm)
  · intro hall hP1ne
    have hfilt_eq : P₁.filter (λ v ↦ ¬ isMatched F₁ c v) = P₁.filter (λ v ↦ ¬ isMatched F c v) := by
      ext v; simp only [mf]
      constructor
      · rintro ⟨hv, h⟩; exact ⟨hv, λ hm ↦ h (h1mono c v hm)⟩
      · rintro ⟨hv, _⟩; exact ⟨hv, λ hm ↦ hall v hv (h2mono c v hm)⟩
    have hU1_zero : #U₁ = 0 := by rw [hfilt_eq] at h1rem; omega
    have ⟨v0, hv0⟩ := hP1ne
    have hv0F : ¬ isMatched F c v0 := λ hm ↦ hall v0 hv0 (h2mono c v0 (h1mono c v0 hm))
    have hP1pos : 0 < (P₁.filter (λ v ↦ ¬ isMatched F c v)).card :=
      posC.mpr ⟨v0, mf.mpr ⟨hv0, hv0F⟩⟩
    exact card_eq_zero.mp (by omega)

/-- Helper: cardinality of `A \ (B ∪ C)` is at least `|A| - |A ∩ B| - |A ∩ C|`. -/
lemma card_sdiff_union_ge {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #A ≤ (A \ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card := by
  have h1 := partC A (B ∪ C)
  have h2 : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := inter_union_distrib_left A B C
  have h3 := card_union_le (A ∩ B) (A ∩ C)
  rw [h2] at h1; omega

/-- Helper: cardinality of `A \ (B ∪ C ∪ D)` is at least `|A| - |A ∩ B| - |A ∩ C| - |A ∩ D|`. -/
lemma card_sdiff_union3_ge {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    #A ≤ (A \ (B ∪ C ∪ D)).card + (A ∩ B).card + (A ∩ C).card + (A ∩ D).card := by
  have h1 := partC A (B ∪ C ∪ D)
  have h2 : A ∩ (B ∪ C ∪ D) = (A ∩ B) ∪ (A ∩ C) ∪ (A ∩ D) := by
    rw [inter_union_distrib_left, inter_union_distrib_left]
  have h3 := card_union_le ((A ∩ B) ∪ (A ∩ C)) (A ∩ D)
  have h4 := card_union_le (A ∩ B) (A ∩ C)
  rw [h2] at h1; omega

-- All three disjoint-pair cases use the same sets and cardinality bounds.
private lemma regions {n : ℕ} (B : B4 n)
    (hB3 : Large B)
    (lin : Thin B)
    (h01 : Dj (B 0) (B 1)) :
  let ℋ : Sys n := Ω.image B
  let S : Ix 3 → Vs n := ![B 0 ∪ B 1, B 2, B 3]
  let Z : Vs n := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  let A : B4 n :=
    ![B 0 \ (B 2 ∪ B 3), B 1 \ (B 2 ∪ B 3), B 2 \ (B 0 ∪ B 1 ∪ B 3), B 3 \ (B 0 ∪ B 1 ∪ B 2)]
  let X : B4 n := λ i ↦ if #(B i) = 3 then A i else ∅
  (∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i) ∧
  (∀ v ∈ Z, ∀ c : Ix 3, v ∉ S c) ∧
  (∀ z ∈ Z, ∀ y : Ix n, ∀ E ∈ ℋ, ¬ (z ∈ E ∧ y ∈ E)) ∧
  (∀ i : Ix 4, ∀ v ∈ A i, v ∈ B i ∧ ∀ j : Ix 4, j ≠ i → v ∉ B j) ∧
  (∀ i : Ix 4, X i ⊆ A i) ∧
  (∀ i : Ix 4, ∀ v ∈ A i, v ∉ Z) ∧
  (∀ i j : Ix 4, i ≠ j → Dj (A i) (A j)) ∧
  (∀ i : Ix 4, ∀ u ∈ A i, ∀ v : Ix n, v ∉ B i → ∀ E ∈ ℋ, ¬ (u ∈ E ∧ v ∈ E)) ∧
  (2 ≤ (B 0 \ B 2).card) ∧
  (2 ≤ (B 1 \ B 2).card) ∧
  (2 ≤ (B 0 \ B 3).card) ∧
  (2 ≤ (B 1 \ B 3).card) ∧
  (2 ≤ (B 2 \ B 3).card) ∧
  (2 ≤ (B 3 \ B 2).card) ∧
  (1 ≤ (B 2 \ (B 0 ∪ B 1)).card) ∧
  (1 ≤ (B 3 \ (B 1 ∪ B 2)).card) ∧
  (1 ≤ (B 2 \ (B 0 ∪ B 3)).card) ∧
  (1 ≤ #(A 0)) ∧
  (1 ≤ #(A 1)) := by
  intro ℋ S Z A X
  have hZB : ∀ v ∈ Z, ∀ i : Ix 4, v ∉ B i := by
    intro v hv i; have h := (md.mp hv).2; simp only [mOr, not_or] at h
    fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2
  have hZS : ∀ v ∈ Z, ∀ c : Ix 3, v ∉ S c := by
    intro v hv c; fin_cases c
    · simp only [S, at0, Fin.zero_eta, mOr, not_or]
      exact ⟨hZB v hv 0, hZB v hv 1⟩
    · simpa [S] using hZB v hv 2
    · simpa [S] using hZB v hv 3
  have hfreeZ : ∀ z ∈ Z, ∀ y : Ix n, ∀ E ∈ ℋ, ¬ (z ∈ E ∧ y ∈ E) := by
    intro z hz y E hE ⟨hzE, _⟩
    obtain ⟨i, _, rfl⟩ := mi.mp hE
    exact hZB z hz i hzE
  have aB : ∀ i : Ix 4, ∀ v ∈ A i, v ∈ B i ∧ ∀ j : Ix 4, j ≠ i → v ∉ B j := by
    intro i v hv
    fin_cases i
    · have ⟨h0, h23⟩ := md.mp hv
      simp only [mOr, not_or] at h23
      refine ⟨h0, λ j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · exact dL.mp h01 h0
      · exact h23.1
      · exact h23.2
    · have ⟨h1, h23⟩ := md.mp hv
      simp only [mOr, not_or] at h23
      refine ⟨h1, λ j hj ↦ ?_⟩
      fin_cases j
      · exact dR.mp h01 h1
      · exact (hj rfl).elim
      · exact h23.1
      · exact h23.2
    · have ⟨h2, h013⟩ := md.mp hv
      simp only [mOr, not_or] at h013
      refine ⟨h2, λ j hj ↦ ?_⟩
      fin_cases j
      · exact h013.1.1
      · exact h013.1.2
      · exact (hj rfl).elim
      · exact h013.2
    · have ⟨h3, h012⟩ := md.mp hv
      simp only [mOr, not_or] at h012
      refine ⟨h3, λ j hj ↦ ?_⟩
      fin_cases j
      · exact h012.1.1
      · exact h012.1.2
      · exact h012.2
      · exact (hj rfl).elim
  have hXA : ∀ i : Ix 4, X i ⊆ A i := λ i ↦ by
    dsimp only [ X]; split_ifs; exact Subset.rfl; exact empty_subset _
  have hAZ : ∀ i : Ix 4, ∀ v ∈ A i, v ∉ Z := λ i v hv hZ ↦ hZB v hZ i (aB i v hv).1
  have hdA : ∀ i j : Ix 4, i ≠ j → Dj (A i) (A j) := by
    intro i j hij; rw [dL]; intro v hvi hvj
    exact (aB i v hvi).2 j hij.symm (aB j v hvj).1
  have fA : ∀ i : Ix 4, ∀ u ∈ A i, ∀ v : Ix n, v ∉ B i → ∀ E ∈ ℋ, ¬ (u ∈ E ∧ v ∈ E) := by
    intro i u hu v hv E hE ⟨huE, hvE⟩
    obtain ⟨k, _, rfl⟩ := mi.mp hE
    by_cases hki : k = i
    · subst hki; exact hv hvE
    · exact (aB i u hu).2 k hki huE
  -- Key cardinality lower bounds
  have hB0_m2 : 2 ≤ (B 0 \ B 2).card := card_sdiff_pair_ge (hB3 0) (lin 0 2 (by decide))
  have hB1_m2 : 2 ≤ (B 1 \ B 2).card := card_sdiff_pair_ge (hB3 1) (lin 1 2 (by decide))
  have hB0_m3 : 2 ≤ (B 0 \ B 3).card := card_sdiff_pair_ge (hB3 0) (lin 0 3 (by decide))
  have hB1_m3 : 2 ≤ (B 1 \ B 3).card := card_sdiff_pair_ge (hB3 1) (lin 1 3 (by decide))
  have hB2_m3 : 2 ≤ (B 2 \ B 3).card := card_sdiff_pair_ge (hB3 2) (lin 2 3 (by decide))
  have hB3_m2 : 2 ≤ (B 3 \ B 2).card := card_sdiff_pair_ge (hB3 3) (lin 3 2 (by decide))
  have hB2_m01 : 1 ≤ (B 2 \ (B 0 ∪ B 1)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 1)
    have := hB3 2; have := lin 2 0 (by decide); have := lin 2 1 (by decide); omega
  have hB3_m12 : 1 ≤ (B 3 \ (B 1 ∪ B 2)).card := by
    have h := card_sdiff_union_ge (B 3) (B 1) (B 2)
    have := hB3 3; have := lin 3 1 (by decide); have := lin 3 2 (by decide); omega
  have hB2_m03 : 1 ≤ (B 2 \ (B 0 ∪ B 3)).card := by
    have h := card_sdiff_union_ge (B 2) (B 0) (B 3)
    have := hB3 2; have := lin 2 0 (by decide); have := lin 2 3 (by decide); omega
  have hA0_pos : 1 ≤ #(A 0) := by
    have h := card_sdiff_union_ge (B 0) (B 2) (B 3)
    have := hB3 0; have := lin 0 2 (by decide); have := lin 0 3 (by decide)
    dsimp only [A]; simp only [at0]; omega
  have hA1_pos : 1 ≤ #(A 1) := by
    have h := card_sdiff_union_ge (B 1) (B 2) (B 3)
    have := hB3 1; have := lin 1 2 (by decide); have := lin 1 3 (by decide)
    dsimp only [A]; simp only [at1, at0]; omega
  exact ⟨hZB, hZS, hfreeZ, aB, hXA, hAZ, hdA, fA, hB0_m2, hB1_m2, hB0_m3, hB1_m3, hB2_m3, hB3_m2, hB2_m01, hB3_m12, hB2_m03, hA0_pos, hA1_pos⟩

set_option maxHeartbeats 400000 in
/-- **Disjoint-Pair Theorem (`m = 3`)**: When `B 0` and `B 1` are disjoint, assigning color `0`
to both `B 0` and `B 1` (`S = ![B 0 ∪ B 1, B 2, B 3]`) admits a `MatchFamily` covering all vertex
demands `∀ v, 3 ≤ ∑_{B ∋ v} (|B| - 1) + cov F v`. -/
private lemma disjoint_m3_step1_z2 {n : ℕ} (B : B4 n)
    (hB3 : Large B)
    (lin : Thin B)
    (h01 : Dj (B 0) (B 1))
    (hz2 : (Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)).card = 2) :
    ∃ F1 : MatchFamily (Ω.image B) ![B 0 ∪ B 1, B 2, B 3],
      (∀ v ∈ Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3), ∀ c : Ix 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)) ∧
      (∀ v ∈ B 1, ¬ isMatched F1 1 v) ∧
      (∀ v ∈ B 0, ¬ isMatched F1 2 v) ∧
      ((∃ x ∈ (if #(B 3) = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), cov F1 x = 0) → ∀ v ∈ B 0, ¬ isMatched F1 1 v) ∧
      ((∃ x ∈ (if #(B 2) = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), cov F1 x = 0) → ∀ v ∈ B 1, ¬ isMatched F1 2 v) ∧
      ((Ω \ (Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (λ v ↦ isMatched F1 1 v)).card ≤ 2 ∧
      ((Ω \ (Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (λ v ↦ isMatched F1 2 v)).card ≤ 2 ∧
      ((∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1 1 v) → (B 1 ∩ B 2).Nonempty →
        ∀ x ∈ (if #(B 2) = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), 1 ≤ cov F1 x) ∧
      ((∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1 2 v) → (B 0 ∩ B 3).Nonempty →
        ∀ x ∈ (if #(B 3) = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), 1 ≤ cov F1 x) := by
  let ℋ : Sys n := Ω.image B
  let S : Ix 3 → Vs n := ![B 0 ∪ B 1, B 2, B 3]
  let Z : Vs n := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  let A : B4 n :=
    ![B 0 \ (B 2 ∪ B 3), B 1 \ (B 2 ∪ B 3), B 2 \ (B 0 ∪ B 1 ∪ B 3), B 3 \ (B 0 ∪ B 1 ∪ B 2)]
  let X : B4 n := λ i ↦ if #(B i) = 3 then A i else ∅
  have ⟨hZB, hZS, hfreeZ, aB, hXA, hAZ, hdA, fA, hB0_m2, hB1_m2, hB0_m3, hB1_m3, hB2_m3, hB3_m2, hB2_m01, hB3_m12, hB2_m03, hA0_pos, hA1_pos⟩ := regions B hB3 lin h01

  have ⟨z0, z1, hz01, zE⟩ := card_eq_two.mp hz2
  have z0m : z0 ∈ Z := by dsimp only [Z]; rw [zE]; simp
  have z1m : z1 ∈ Z := by dsimp only [Z]; rw [zE]; simp
  -- Pick a1, b1 from X 3 (prioritizing X 3) then B 0 \ B 2
  have hex1 : ∃ a1 b1 : Ix n, a1 ≠ b1 ∧
      a1 ∈ X 3 ∪ (B 0 \ B 2) ∧ b1 ∈ X 3 ∪ (B 0 \ B 2) ∧
      ((X 3).card ≤ 2 → ∀ x ∈ X 3, x = a1 ∨ x = b1) ∧
      (3 ≤ (X 3).card → a1 ∈ X 3 ∧ b1 ∈ X 3) := by
    by_cases hc : 2 ≤ (X 3).card
    · have ⟨a1, b1, ha1, hb1, hab⟩ := exists_two_of_card_ge_two hc
      refine ⟨a1, b1, hab, inL _ ha1, inL _ hb1, ?_, λ _ ↦ ⟨ha1, hb1⟩⟩
      intro hle x hx
      have heq : X 3 = {a1, b1} := by
        apply Eq.symm; apply eq_of_subset_of_card_le
        · exact insert_subset ha1 (subOne.mpr hb1)
        · rw [card_pair hab]; omega
      rw [heq] at hx; simpa using hx
    · by_cases hc1 : (X 3).card = 1
      · have ⟨a1, ha1eq⟩ := card_eq_one.mp hc1
        have ha1 : a1 ∈ X 3 := ha1eq ▸ by simp
        have ⟨b1, hb1⟩ := posC.mp (by omega : 0 < (B 0 \ B 2).card)
        have hab : a1 ≠ b1 := λ h ↦ (aB 3 a1 (hXA 3 ha1)).2 0 (by decide) (h ▸ (md.mp hb1).1)
        refine ⟨a1, b1, hab, inL _ ha1, inR _ hb1, ?_, λ h ↦ by omega⟩
        intro _ x hx; rw [ha1eq, m1] at hx; exact Or.inl hx
      · have hc0 : X 3 = ∅ := card_eq_zero.mp (by omega)
        have ⟨a1, b1, ha1, hb1, hab⟩ := exists_two_of_card_ge_two hB0_m2
        refine ⟨a1, b1, hab, inR _ ha1, inR _ hb1, ?_, λ h ↦ by omega⟩
        intro _ x hx; rw [hc0] at hx; exact (outZero x hx).elim
  have ⟨a1, b1, hab1, ha1_mem, hb1_mem, h1_cov, h1_big⟩ := hex1
  -- Pick a2, b2 from X 2 (prioritizing X 2) then B 1 \ B 3
  have hex2 : ∃ a2 b2 : Ix n, a2 ≠ b2 ∧
      a2 ∈ X 2 ∪ (B 1 \ B 3) ∧ b2 ∈ X 2 ∪ (B 1 \ B 3) ∧
      ((X 2).card ≤ 2 → ∀ x ∈ X 2, x = a2 ∨ x = b2) ∧
      (3 ≤ (X 2).card → a2 ∈ X 2 ∧ b2 ∈ X 2) := by
    by_cases hc : 2 ≤ (X 2).card
    · have ⟨a2, b2, ha2, hb2, hab⟩ := exists_two_of_card_ge_two hc
      refine ⟨a2, b2, hab, inL _ ha2, inL _ hb2, ?_, λ _ ↦ ⟨ha2, hb2⟩⟩
      intro hle x hx
      have heq : X 2 = {a2, b2} := by
        apply Eq.symm; apply eq_of_subset_of_card_le
        · exact insert_subset ha2 (subOne.mpr hb2)
        · rw [card_pair hab]; omega
      rw [heq] at hx; simpa using hx
    · by_cases hc1 : (X 2).card = 1
      · have ⟨a2, ha2eq⟩ := card_eq_one.mp hc1
        have ha2 : a2 ∈ X 2 := ha2eq ▸ by simp
        have ⟨b2, hb2⟩ := posC.mp (by omega : 0 < (B 1 \ B 3).card)
        have hab : a2 ≠ b2 := λ h ↦ (aB 2 a2 (hXA 2 ha2)).2 1 (by decide) (h ▸ (md.mp hb2).1)
        refine ⟨a2, b2, hab, inL _ ha2, inR _ hb2, ?_, λ h ↦ by omega⟩
        intro _ x hx; rw [ha2eq, m1] at hx; exact Or.inl hx
      · have hc0 : X 2 = ∅ := card_eq_zero.mp (by omega)
        have ⟨a2, b2, ha2, hb2, hab⟩ := exists_two_of_card_ge_two hB1_m3
        refine ⟨a2, b2, hab, inR _ ha2, inR _ hb2, ?_, λ h ↦ by omega⟩
        intro _ x hx; rw [hc0] at hx; exact (outZero x hx).elim
  have ⟨a2, b2, hab2, ha2_mem, hb2_mem, h2_cov, h2_big⟩ := hex2
  have pool₁ : ∀ v ∈ X 3 ∪ (B 0 \ B 2), v ∉ Z ∧ v ∉ B 2 ∧ v ∉ B 1 := by
    intro v hv
    rcases mOr.mp hv with hv | hv
    · exact ⟨hAZ 3 v (hXA 3 hv), (aB 3 v (hXA 3 hv)).2 2 (by decide),
        (aB 3 v (hXA 3 hv)).2 1 (by decide)⟩
    · have ⟨hv0, hv2⟩ := md.mp hv
      exact ⟨λ hZ ↦ hZB v hZ 0 hv0, hv2, dL.mp h01 hv0⟩
  have pool₂ : ∀ v ∈ X 2 ∪ (B 1 \ B 3), v ∉ Z ∧ v ∉ B 3 ∧ v ∉ B 0 := by
    intro v hv
    rcases mOr.mp hv with hv | hv
    · exact ⟨hAZ 2 v (hXA 2 hv), (aB 2 v (hXA 2 hv)).2 3 (by decide),
        (aB 2 v (hXA 2 hv)).2 0 (by decide)⟩
    · have ⟨hv1, hv3⟩ := md.mp hv
      exact ⟨λ hZ ↦ hZB v hZ 1 hv1, hv3, dR.mp h01 hv1⟩
  have hpool12_disj : ∀ u ∈ X 3 ∪ (B 0 \ B 2), ∀ v ∈ X 2 ∪ (B 1 \ B 3), u ≠ v := by
    intro u hu v hv heq; subst heq
    rcases mOr.mp hv with hv | hv
    · exact (pool₁ u hu).2.1 (aB 2 u (hXA 2 hv)).1
    · exact (pool₁ u hu).2.2 (md.mp hv).1
  let L : Ix 3 → List (Ix n × Ix n) := ![ [(z0, z1)], [(z0, a1), (z1, b1)], [(z0, a2), (z1, b2)] ]
  let F1 := mfOfPairs ℋ S L
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact hz01
        · exact ne_of_mem_notMem Z z0m (pool₁ a1 ha1_mem).1
        · exact ne_of_mem_notMem Z z1m (pool₁ b1 hb1_mem).1
        · exact ne_of_mem_notMem Z z0m (pool₂ a2 ha2_mem).1
        · exact ne_of_mem_notMem Z z1m (pool₂ b2 hb2_mem).1)
    (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl <;>
        first | exact hfreeZ z0 z0m _ E hE | exact hfreeZ z1 z1m _ E hE)
    (by intro c p hp; fin_cases c <;> simp [L] at hp <;> rcases hp with rfl | rfl
        · exact ⟨hZS z0 z0m 0, hZS z1 z1m 0⟩
        · exact ⟨hZS z0 z0m 1, (pool₁ a1 ha1_mem).2.1⟩
        · exact ⟨hZS z1 z1m 1, (pool₁ b1 hb1_mem).2.1⟩
        · exact ⟨hZS z0 z0m 2, (pool₂ a2 ha2_mem).2.1⟩
        · exact ⟨hZS z1 z1m 2, (pool₂ b2 hb2_mem).2.1⟩)
    (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;>
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | exact (hne rfl).elim | (
          apply pair_disj_of_ne <;> first
            | exact hz01 | exact hz01.symm | exact hab1 | exact hab1.symm | exact hab2 | exact hab2.symm
            | exact ne_of_mem_notMem Z (by assumption) (pool₁ _ (by assumption)).1
            | exact ne_of_notMem_mem Z (pool₁ _ (by assumption)).1 (by assumption)
            | exact ne_of_mem_notMem Z (by assumption) (pool₂ _ (by assumption)).1
            | exact ne_of_notMem_mem Z (pool₂ _ (by assumption)).1 (by assumption)))
    (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
          simp [L] at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          all_goals
            first
            | exact pair_Z_nonZ_ne_Z_Z z0m z1m (pool₁ _ (by assumption)).1 heq
            | exact pair_Z_nonZ_ne_Z_Z z0m z1m (pool₁ _ (by assumption)).1 heq.symm
            | exact pair_Z_nonZ_ne_Z_Z z0m z1m (pool₂ _ (by assumption)).1 heq
            | exact pair_Z_nonZ_ne_Z_Z z0m z1m (pool₂ _ (by assumption)).1 heq.symm
            | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (pool₁ _ (by assumption)).1 (pool₂ _ (by assumption)).1] at heq
               exact hpool12_disj _ (by assumption) _ (by assumption) heq.2)
            | (rw [pair_Z_nonZ_eq_iff (by assumption) (by assumption) (pool₂ _ (by assumption)).1 (pool₁ _ (by assumption)).1] at heq
               exact hpool12_disj _ (by assumption) _ (by assumption) heq.2.symm)))
  refine ⟨F1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv c; rw [zE] at hv; simp only [mI, m1] at hv
    rw [matched_pairs]; rcases hv with rfl | rfl <;> fin_cases c <;>
      simp [L]
  · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mi.mp he
    have hp' := mSet.mp hp
    fin_cases c <;> simp [L] at hp' <;> rcases hp' with rfl | rfl <;>
      first | exact ⟨z0, mem_insert_self _ _, z0m⟩ | exact ⟨z1, mem_insert_self _ _, z1m⟩
  · intro v hv hm; rw [matched_pairs] at hm; have ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZB v z0m 1 hv
    · exact (pool₁ v ha1_mem).2.2 hv
    · exact hZB v z1m 1 hv
    · exact (pool₁ v hb1_mem).2.2 hv
  · intro v hv hm; rw [matched_pairs] at hm; have ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZB v z0m 0 hv
    · exact (pool₂ v ha2_mem).2.2 hv
    · exact hZB v z1m 0 hv
    · exact (pool₂ v hb2_mem).2.2 hv
  · rintro ⟨x, hx, hcov0⟩ v hv0 hm
    have h3le : 3 ≤ (X 3).card := by
      by_contra hlt
      have hor := h1_cov (by omega) x hx
      have h1 : isMatched F1 1 x := by
        rw [matched_pairs]
        rcases hor with rfl | rfl <;> simp [L]
      have := cov_ge_of_isMatched_one 1 h1; omega
    have ⟨ha1X, hb1X⟩ := h1_big h3le
    rw [matched_pairs] at hm; have ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZB v z0m 0 hv0
    · exact (aB 3 v (hXA 3 ha1X)).2 0 (by decide) hv0
    · exact hZB v z1m 0 hv0
    · exact (aB 3 v (hXA 3 hb1X)).2 0 (by decide) hv0
  · rintro ⟨x, hx, hcov0⟩ v hv1 hm
    have h3le : 3 ≤ (X 2).card := by
      by_contra hlt
      have hor := h2_cov (by omega) x hx
      have h2 : isMatched F1 2 x := by
        rw [matched_pairs]
        rcases hor with rfl | rfl <;> simp [L]
      have := cov_ge_of_isMatched_one 2 h2; omega
    have ⟨ha2X, hb2X⟩ := h2_big h3le
    rw [matched_pairs] at hm; have ⟨p, hp, hv'⟩ := hm
    simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact hZB v z0m 1 hv1
    · exact (aB 2 v (hXA 2 ha2X)).2 1 (by decide) hv1
    · exact hZB v z1m 1 hv1
    · exact (aB 2 v (hXA 2 hb2X)).2 1 (by decide) hv1
  · have hL : (Ω \ Z).filter (λ v ↦ isMatched F1 1 v) ⊆ {a1, b1} := by
      intro v hv; have ⟨hvZ, hm⟩ := mf.mp hv
      have hvnotZ : v ∉ Z := (md.mp hvZ).2
      rw [matched_pairs] at hm; have ⟨p, hp, hv'⟩ := hm
      simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (hvnotZ z0m).elim
      · exact mem_insert_self _ _
      · exact (hvnotZ z1m).elim
      · exact mem_insert_of_mem (mem_singleton_self _)
    calc ((Ω \ Z).filter (λ v ↦ isMatched F1 1 v)).card ≤ ({a1, b1} : Vs n).card := monoC hL
      _ ≤ 2 := card_le_two
  · have hL : (Ω \ Z).filter (λ v ↦ isMatched F1 2 v) ⊆ {a2, b2} := by
      intro v hv; have ⟨hvZ, hm⟩ := mf.mp hv
      have hvnotZ : v ∉ Z := (md.mp hvZ).2
      rw [matched_pairs] at hm; have ⟨p, hp, hv'⟩ := hm
      simp [L] at hp; rcases hp with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (hvnotZ z0m).elim
      · exact mem_insert_self _ _
      · exact (hvnotZ z1m).elim
      · exact mem_insert_of_mem (mem_singleton_self _)
    calc ((Ω \ Z).filter (λ v ↦ isMatched F1 2 v)).card ≤ ({a2, b2} : Vs n).card := monoC hL
      _ ≤ 2 := card_le_two
  · intro _ h12 x hx
    have hB2eq : #(B 2) = 3 := by split_ifs at hx with h; exact h; exact (outZero x hx).elim
    have hX2le : (X 2).card ≤ 2 := by
      have ⟨q, hq⟩ := h12
      have hL : X 2 ⊆ B 2 \ {q} := λ v hv ↦ md.mpr ⟨(aB 2 v (hXA 2 hv)).1,
        λ h ↦ (aB 2 v (hXA 2 hv)).2 1 (by decide) (m1.mp h ▸ (mb.mp hq).1)⟩
      have hc : (B 2 \ {q}).card = 2 := by rw [card_sdiff_of_subset (subOne.mpr (mb.mp hq).2), card_singleton, hB2eq]
      calc (X 2).card ≤ (B 2 \ {q}).card := monoC hL
        _ = 2 := hc
    have hor := h2_cov hX2le x hx
    apply cov_ge_of_isMatched_one 2
    rw [matched_pairs]
    rcases hor with rfl | rfl <;> simp [L]
  · intro _ h03 x hx
    have hB3eq : #(B 3) = 3 := by split_ifs at hx with h; exact h; exact (outZero x hx).elim
    have hX3le : (X 3).card ≤ 2 := by
      have ⟨q, hq⟩ := h03
      have hL : X 3 ⊆ B 3 \ {q} := λ v hv ↦ md.mpr ⟨(aB 3 v (hXA 3 hv)).1,
        λ h ↦ (aB 3 v (hXA 3 hv)).2 0 (by decide) (m1.mp h ▸ (mb.mp hq).1)⟩
      have hc : (B 3 \ {q}).card = 2 := by rw [card_sdiff_of_subset (subOne.mpr (mb.mp hq).2), card_singleton, hB3eq]
      calc (X 3).card ≤ (B 3 \ {q}).card := monoC hL
        _ = 2 := hc
    have hor := h1_cov hX3le x hx
    apply cov_ge_of_isMatched_one 1
    rw [matched_pairs]
    rcases hor with rfl | rfl <;> simp [L]

private lemma disjoint_m3_step1 {n : ℕ} (B : B4 n)
    (hB3 : Large B)
    (lin : Thin B)
    (h01 : Dj (B 0) (B 1)) :
    ∃ F1 : MatchFamily (Ω.image B) ![B 0 ∪ B 1, B 2, B 3],
      (∀ v ∈ Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3), ∀ c : Ix 3, isMatched F1 c v) ∧
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)) ∧
      (∀ v ∈ B 1, ¬ isMatched F1 1 v) ∧
      (∀ v ∈ B 0, ¬ isMatched F1 2 v) ∧
      ((∃ x ∈ (if #(B 3) = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), cov F1 x = 0) → ∀ v ∈ B 0, ¬ isMatched F1 1 v) ∧
      ((∃ x ∈ (if #(B 2) = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), cov F1 x = 0) → ∀ v ∈ B 1, ¬ isMatched F1 2 v) ∧
      ((Ω \ (Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (λ v ↦ isMatched F1 1 v)).card ≤ 2 ∧
      ((Ω \ (Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3))).filter (λ v ↦ isMatched F1 2 v)).card ≤ 2 ∧
      ((∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1 1 v) → (B 1 ∩ B 2).Nonempty →
        ∀ x ∈ (if #(B 2) = 3 then B 2 \ (B 0 ∪ B 1 ∪ B 3) else ∅), 1 ≤ cov F1 x) ∧
      ((∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1 2 v) → (B 0 ∩ B 3).Nonempty →
        ∀ x ∈ (if #(B 3) = 3 then B 3 \ (B 0 ∪ B 1 ∪ B 2) else ∅), 1 ≤ cov F1 x) := by
  let ℋ : Sys n := Ω.image B
  let S : Ix 3 → Vs n := ![B 0 ∪ B 1, B 2, B 3]
  let Z : Vs n := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  let A : B4 n :=
    ![B 0 \ (B 2 ∪ B 3), B 1 \ (B 2 ∪ B 3), B 2 \ (B 0 ∪ B 1 ∪ B 3), B 3 \ (B 0 ∪ B 1 ∪ B 2)]
  let X : B4 n := λ i ↦ if #(B i) = 3 then A i else ∅
  have ⟨hZB, hZS, hfreeZ, aB, hXA, hAZ, hdA, fA, hB0_m2, hB1_m2, hB0_m3, hB1_m3, hB2_m3, hB3_m2, hB2_m01, hB3_m12, hB2_m03, hA0_pos, hA1_pos⟩ := regions B hB3 lin h01

  by_cases hz0 : #Z = 0
  · refine ⟨emptyMF ℋ S, ?_, by simp [emptyMF],
      λ _ _ ↦ isMatched_emptyMF _ _, λ _ _ ↦ isMatched_emptyMF _ _,
      λ _ _ _ ↦ isMatched_emptyMF _ _, λ _ _ _ ↦ isMatched_emptyMF _ _,
      by rw [filter_eq_empty_iff.mpr λ _ _ ↦ isMatched_emptyMF _ _]; simp,
      by rw [filter_eq_empty_iff.mpr λ _ _ ↦ isMatched_emptyMF _ _]; simp, ?_, ?_⟩
    · intro v hv; have := posC.mpr ⟨v, hv⟩; dsimp only [Z] at hz0; omega
    · intro hall; have ⟨v, hv⟩ := posC.mp (by omega : 0 < (B 3 \ (B 1 ∪ B 2)).card)
      exact (isMatched_emptyMF 1 v (hall v hv)).elim
    · intro hall; have ⟨v, hv⟩ := posC.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 3)).card)
      exact (isMatched_emptyMF 2 v (hall v hv)).elim
  by_cases hz2 : #Z = 2
  · exact disjoint_m3_step1_z2 B hB3 lin h01 hz2
  -- Remaining cases: z = 1, odd z ≥ 3, or even z ≥ 4!
  -- Choose w0, w1, w2 once for z = 1 and odd z ≥ 3
  have hex_w0 : ∃ w0 : Ix n, w0 ∈ (B 2 ∪ B 3) \ (B 0 ∪ B 1) ∧ ((X 2 ∪ X 3).Nonempty → w0 ∈ X 2 ∪ X 3) := by
    by_cases h : (X 2 ∪ X 3).Nonempty
    · refine ⟨h.choose, ?_, λ _ ↦ h.choose_spec⟩
      rcases mOr.mp h.choose_spec with h2 | h3
      · exact md.mpr ⟨inL _ (aB 2 _ (hXA 2 h2)).1,
          by simp [(aB 2 _ (hXA 2 h2)).2 0 (by decide), (aB 2 _ (hXA 2 h2)).2 1 (by decide)]⟩
      · exact md.mpr ⟨inR _ (aB 3 _ (hXA 3 h3)).1,
          by simp [(aB 3 _ (hXA 3 h3)).2 0 (by decide), (aB 3 _ (hXA 3 h3)).2 1 (by decide)]⟩
    · have ⟨v, hv⟩ := posC.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 1)).card)
      exact ⟨v, md.mpr ⟨inL _ (md.mp hv).1, (md.mp hv).2⟩, λ hne ↦ (h hne).elim⟩
  have ⟨w0, hw0_W0, hw0_X23⟩ := hex_w0
  have hw0_notZ : w0 ∉ Z := λ hZ ↦ by
    rcases mOr.mp (md.mp hw0_W0).1 with h2 | h3
    · exact hZB w0 hZ 2 h2
    · exact hZB w0 hZ 3 h3
  have hw0_notS0 : w0 ∉ S 0 := (md.mp hw0_W0).2
  have hex_w1 : ∃ w1 : Ix n, w1 ∉ Z ∧ w1 ∉ S 1 ∧ w1 ≠ w0 ∧ w1 ∉ B 1 ∧
      ((X 3 |>.erase w0).Nonempty → w1 ∈ (X 3).erase w0) := by
    by_cases h : (X 3 |>.erase w0).Nonempty
    · have hm := h.choose_spec
      have hne := (meS.mp hm).1
      have hX3 := (meS.mp hm).2
      exact ⟨h.choose, hAZ 3 _ (hXA 3 hX3), (aB 3 _ (hXA 3 hX3)).2 2 (by decide), hne,
        (aB 3 _ (hXA 3 hX3)).2 1 (by decide), λ _ ↦ hm⟩
    · have ⟨v, hv⟩ := posC.mp (by omega : 0 < (B 0 \ B 2).card)
      have ⟨h0, h2⟩ := md.mp hv
      exact ⟨v, λ hZ ↦ hZB _ hZ 0 h0, h2,
        λ heq ↦ hw0_notS0 (heq ▸ inL _ h0),
        dL.mp h01 h0, λ hne ↦ (h hne).elim⟩
  have ⟨w1, wP⟩ := hex_w1
  have hex_w2 : ∃ w2 : Ix n, w2 ∉ Z ∧ w2 ∉ S 2 ∧ w2 ≠ w0 ∧ w2 ≠ w1 ∧ w2 ∉ B 0 ∧
      ((X 2 |>.erase w0).Nonempty → w2 ∈ (X 2).erase w0) := by
    by_cases h : (X 2 |>.erase w0).Nonempty
    · have hm := h.choose_spec
      have hne := (meS.mp hm).1
      have hX2 := (meS.mp hm).2
      refine ⟨h.choose, hAZ 2 _ (hXA 2 hX2), (aB 2 _ (hXA 2 hX2)).2 3 (by decide), hne,
        λ heq ↦ wP.2.1 (heq ▸ (aB 2 _ (hXA 2 hX2)).1),
        (aB 2 _ (hXA 2 hX2)).2 0 (by decide), λ _ ↦ hm⟩
    · have ⟨v, hv⟩ := posC.mp (by omega : 0 < (B 1 \ B 3).card)
      have ⟨h1, h3⟩ := md.mp hv
      exact ⟨v, λ hZ ↦ hZB _ hZ 1 h1, h3,
        λ heq ↦ hw0_notS0 (heq ▸ inR _ h1),
        λ heq ↦ wP.2.2.2.1 (heq ▸ h1),
        dR.mp h01 h1, λ hne ↦ (h hne).elim⟩
  have ⟨w2, wQ⟩ := hex_w2
  -- Helper lemma for odd-z Step-1 properties given F1 where non-Z matched in c is subset of {w c}
  let w : Ix 3 → Ix n := ![w0, w1, w2]
  have hodd_finish : ∀ (F1 : MatchFamily ℋ S),
      (∀ v ∈ Z, ∀ c : Ix 3, isMatched F1 c v) →
      (∀ c, ∀ e ∈ F1.M c, ∃ x ∈ e, x ∈ Z) →
      (∀ c : Ix 3, isMatched F1 c (w c)) →
      (∀ c : Ix 3, ∀ v, v ∉ Z → isMatched F1 c v → v = w c) →
      ∃ F1' : MatchFamily ℋ S,
        (∀ v ∈ Z, ∀ c : Ix 3, isMatched F1' c v) ∧
        (∀ c, ∀ e ∈ F1'.M c, ∃ x ∈ e, x ∈ Z) ∧
        (∀ v ∈ B 1, ¬ isMatched F1' 1 v) ∧
        (∀ v ∈ B 0, ¬ isMatched F1' 2 v) ∧
        ((∃ x ∈ X 3, cov F1' x = 0) → ∀ v ∈ B 0, ¬ isMatched F1' 1 v) ∧
        ((∃ x ∈ X 2, cov F1' x = 0) → ∀ v ∈ B 1, ¬ isMatched F1' 2 v) ∧
        ((Ω \ Z).filter (λ v ↦ isMatched F1' 1 v)).card ≤ 2 ∧
        ((Ω \ Z).filter (λ v ↦ isMatched F1' 2 v)).card ≤ 2 ∧
        ((∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1' 1 v) → (B 1 ∩ B 2).Nonempty → ∀ x ∈ X 2, 1 ≤ cov F1' x) ∧
        ((∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1' 2 v) → (B 0 ∩ B 3).Nonempty → ∀ x ∈ X 3, 1 ≤ cov F1' x) := by
    intro F1 hZ' hhit hwm hout
    refine ⟨F1, hZ', hhit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv1 hm
      have := hout 1 v (λ hZ ↦ hZB v hZ 1 hv1) hm
      rw [this] at hv1; exact wP.2.2.2.1 hv1
    · intro v hv0 hm
      have := hout 2 v (λ hZ ↦ hZB v hZ 0 hv0) hm
      rw [this] at hv0; exact wQ.2.2.2.2.1 hv0
    · rintro ⟨x, hx, hcov0⟩ v hv0 hm
      have hxne : x ≠ w0 := λ h ↦ by
        have h0 := hwm 0; dsimp only [w, at0] at h0
        have := cov_ge_of_isMatched_one 0 (h.symm ▸ h0); omega
      have hw1X3 := wP.2.2.2.2 ⟨x, meS.mpr ⟨hxne, hx⟩⟩
      have hv1 := hout 1 v (λ hZ ↦ hZB v hZ 0 hv0) hm
      rw [hv1] at hv0; exact (aB 3 w1 (hXA 3 (meS.mp hw1X3).2)).2 0 (by decide) hv0
    · rintro ⟨x, hx, hcov0⟩ v hv1 hm
      have hxne : x ≠ w0 := λ h ↦ by
        have h0 := hwm 0; dsimp only [w, at0] at h0
        have := cov_ge_of_isMatched_one 0 (h.symm ▸ h0); omega
      have hw2X2 := wQ.2.2.2.2.2 ⟨x, meS.mpr ⟨hxne, hx⟩⟩
      have hv2 := hout 2 v (λ hZ ↦ hZB v hZ 1 hv1) hm
      rw [hv2] at hv1; exact (aB 2 w2 (hXA 2 (meS.mp hw2X2).2)).2 1 (by decide) hv1
    · have hL : (Ω \ Z).filter (λ v ↦ isMatched F1 1 v) ⊆ {w1} := λ v hv ↦
        m1.mpr (hout 1 v (md.mp (mf.mp hv).1).2 (mf.mp hv).2)
      calc ((Ω \ Z).filter (λ v ↦ isMatched F1 1 v)).card ≤ ({w1} : Vs n).card := monoC hL
        _ ≤ 2 := by simp
    · have hL : (Ω \ Z).filter (λ v ↦ isMatched F1 2 v) ⊆ {w2} := λ v hv ↦
        m1.mpr (hout 2 v (md.mp (mf.mp hv).1).2 (mf.mp hv).2)
      calc ((Ω \ Z).filter (λ v ↦ isMatched F1 2 v)).card ≤ ({w2} : Vs n).card := monoC hL
        _ ≤ 2 := by simp
    · intro hall h12 x hx
      have hw0_notX3 : w0 ∉ X 3 := by
        intro h3
        have hmem : w0 ∈ B 3 \ (B 1 ∪ B 2) := md.mpr ⟨(aB 3 w0 (hXA 3 h3)).1,
          by simp [(aB 3 w0 (hXA 3 h3)).2 1 (by decide), (aB 3 w0 (hXA 3 h3)).2 2 (by decide)]⟩
        exact wP.2.2.1 (hout 1 w0 hw0_notZ (hall w0 hmem)).symm
      have hw0X2 : w0 ∈ X 2 := by
        rcases mOr.mp (hw0_X23 ⟨x, inL _ hx⟩) with h2 | h3
        · exact h2
        · exact (hw0_notX3 h3).elim
      by_cases hxw0 : x = w0
      · exact cov_ge_of_isMatched_one 0 (hxw0 ▸ hwm 0)
      · have hB2eq : #(B 2) = 3 := by dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero x hx).elim
        have ⟨q, hq⟩ := h12
        have hX2le : (X 2).card ≤ 2 := by
          have hL : X 2 ⊆ B 2 \ {q} := λ v hv ↦ md.mpr ⟨(aB 2 v (hXA 2 hv)).1,
            λ h ↦ (aB 2 v (hXA 2 hv)).2 1 (by decide) (m1.mp h ▸ (mb.mp hq).1)⟩
          have hc : (B 2 \ {q}).card = 2 := by rw [card_sdiff_of_subset (subOne.mpr (mb.mp hq).2), card_singleton, hB2eq]
          calc (X 2).card ≤ (B 2 \ {q}).card := monoC hL
            _ = 2 := hc
        have her_le : ((X 2).erase w0).card ≤ 1 := by rw [card_erase_of_mem hw0X2]; omega
        have hx_er : x ∈ (X 2).erase w0 := meS.mpr ⟨hxw0, hx⟩
        have hw2_er := wQ.2.2.2.2.2 ⟨x, hx_er⟩
        have hx_eq : x = w2 := leOne.mp her_le x hx_er w2 hw2_er
        exact cov_ge_of_isMatched_one 2 (hx_eq ▸ hwm 2)
    · intro hall h03 x hx
      have hw0_notX2 : w0 ∉ X 2 := by
        intro h2
        have hmem : w0 ∈ B 2 \ (B 0 ∪ B 3) := md.mpr ⟨(aB 2 w0 (hXA 2 h2)).1,
          by simp [(aB 2 w0 (hXA 2 h2)).2 0 (by decide), (aB 2 w0 (hXA 2 h2)).2 3 (by decide)]⟩
        exact wQ.2.2.1 (hout 2 w0 hw0_notZ (hall w0 hmem)).symm
      have hw0X3 : w0 ∈ X 3 := by
        rcases mOr.mp (hw0_X23 ⟨x, inR _ hx⟩) with h2 | h3
        · exact (hw0_notX2 h2).elim
        · exact h3
      by_cases hxw0 : x = w0
      · exact cov_ge_of_isMatched_one 0 (hxw0 ▸ hwm 0)
      · have hB3eq : #(B 3) = 3 := by dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero x hx).elim
        have ⟨q, hq⟩ := h03
        have hX3le : (X 3).card ≤ 2 := by
          have hL : X 3 ⊆ B 3 \ {q} := λ v hv ↦ md.mpr ⟨(aB 3 v (hXA 3 hv)).1,
            λ h ↦ (aB 3 v (hXA 3 hv)).2 0 (by decide) (m1.mp h ▸ (mb.mp hq).1)⟩
          have hc : (B 3 \ {q}).card = 2 := by rw [card_sdiff_of_subset (subOne.mpr (mb.mp hq).2), card_singleton, hB3eq]
          calc (X 3).card ≤ (B 3 \ {q}).card := monoC hL
            _ = 2 := hc
        have her_le : ((X 3).erase w0).card ≤ 1 := by rw [card_erase_of_mem hw0X3]; omega
        have hx_er : x ∈ (X 3).erase w0 := meS.mpr ⟨hxw0, hx⟩
        have hw1_er := wP.2.2.2.2 ⟨x, hx_er⟩
        have hx_eq : x = w1 := leOne.mp her_le x hx_er w1 hw1_er
        exact cov_ge_of_isMatched_one 1 (hx_eq ▸ hwm 1)
  by_cases hz1 : #Z = 1
  · have ⟨z0, zE⟩ := card_eq_one.mp hz1
    have z0m : z0 ∈ Z := by rw [zE]; simp
    let L : Ix 3 → List (Ix n × Ix n) := ![ [(z0, w0)], [(z0, w1)], [(z0, w2)] ]
    let F1 := mfOfPairs ℋ S L
      (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp
          · exact ne_of_mem_notMem Z z0m hw0_notZ
          · exact ne_of_mem_notMem Z z0m wP.1
          · exact ne_of_mem_notMem Z z0m wQ.1)
      (by intro c p hp E hE; fin_cases c <;> simp [L] at hp <;> subst hp <;> exact hfreeZ z0 z0m _ E hE)
      (by intro c p hp; fin_cases c <;> simp [L] at hp <;> subst hp
          · exact ⟨hZS z0 z0m 0, hw0_notS0⟩
          · exact ⟨hZS z0 z0m 1, wP.2.1⟩
          · exact ⟨hZS z0 z0m 2, wQ.2.1⟩)
      (by intro c p hp q hq hne; fin_cases c <;> simp [L] at hp hq <;> subst hp <;> subst hq <;> exact (hne rfl).elim)
      (by intro c₁ c₂ hne p hp q hq heq; fin_cases c₁ <;> fin_cases c₂ <;> first | exact (hne rfl).elim | (
            simp [L] at hp hq; subst hp; subst hq
            first
            | (rw [pair_Z_nonZ_eq_iff z0m z0m hw0_notZ wP.1] at heq; exact wP.2.2.1 heq.2.symm)
            | (rw [pair_Z_nonZ_eq_iff z0m z0m wP.1 hw0_notZ] at heq; exact wP.2.2.1 heq.2)
            | (rw [pair_Z_nonZ_eq_iff z0m z0m hw0_notZ wQ.1] at heq; exact wQ.2.2.1 heq.2.symm)
            | (rw [pair_Z_nonZ_eq_iff z0m z0m wQ.1 hw0_notZ] at heq; exact wQ.2.2.1 heq.2)
            | (rw [pair_Z_nonZ_eq_iff z0m z0m wP.1 wQ.1] at heq; exact wQ.2.2.2.1 heq.2.symm)
            | (rw [pair_Z_nonZ_eq_iff z0m z0m wQ.1 wP.1] at heq; exact wQ.2.2.2.1 heq.2)))
    refine hodd_finish F1 ?_ ?_ ?_ ?_
    · intro v hv c; rw [zE, m1] at hv; subst hv
      rw [matched_pairs]
      fin_cases c
      · exact ⟨(v, w0), by simp [L], Or.inl rfl⟩
      · exact ⟨(v, w1), by simp [L], Or.inl rfl⟩
      · exact ⟨(v, w2), by simp [L], Or.inl rfl⟩
    · intro c e he; dsimp only [F1, mfOfPairs] at he; obtain ⟨p, hp, rfl⟩ := mi.mp he
      have hp' := mSet.mp hp; fin_cases c <;> simp [L] at hp' <;> subst hp' <;> exact ⟨z0, mem_insert_self _ _, z0m⟩
    · intro c; rw [matched_pairs]
      fin_cases c
      · exact ⟨(z0, w0), by simp [L], Or.inr rfl⟩
      · exact ⟨(z0, w1), by simp [L], Or.inr rfl⟩
      · exact ⟨(z0, w2), by simp [L], Or.inr rfl⟩
    · intro c v hvZ hm; rw [matched_pairs] at hm; have ⟨p, hp, hv'⟩ := hm
      fin_cases c <;> simp [L] at hp <;> subst hp <;> rcases hv' with rfl | rfl <;>
        first | exact (hvZ z0m).elim | rfl
  · -- z ≥ 3: circleZFamily!
    have hbig : (#Z % 2 = 1 ∧ 3 ≤ #Z) ∨ (#Z % 2 = 0 ∧ 4 ≤ #Z) := by omega
    have ⟨F1, hF1_cov, hF1_out, hF1_hitZ⟩ := circleZFamily ℋ S Z
      (λ E hE ↦ by obtain ⟨i, _, rfl⟩ := mi.mp hE; exact dL.mpr λ v hv ↦ hZB v hv i)
      (λ c ↦ dL.mpr λ v hv ↦ hZS v hv c)
      w
      (λ c ↦ by fin_cases c; exact hw0_notZ; exact wP.1; exact wQ.1)
      (λ c ↦ by fin_cases c; exact hw0_notS0; exact wP.2.1; exact wQ.2.1)
      hbig
    by_cases hodd : #Z % 2 = 1
    · -- Note: in odd circleZFamily, `w c` is actually matched in color `c`!
      have hwm : ∀ c : Ix 3, isMatched F1 c (w c) := by
        intro c
        -- circleZFamily inserts `{ez c, w c}` into `F1.M c` when `Z.card % 2 = 1`!
        -- Wait: since `hF1_cov` gives all `z ∈ Z` matched, let's check directly by counting or parity:
        -- Actually, in `M c`, every edge either has 2 vertices in `Z` or 1 vertex in `Z` and `w c`.
        -- Since `Z.card` is odd and `F1.M c` is a matching covering all of `Z`, there MUST be an edge
        -- with 1 vertex in `Z` and 1 vertex outside `Z`, which by `hF1_out` MUST be `w c`!
        by_contra hN
        have hallZ : ∀ e ∈ F1.M c, e ⊆ Z := by
          intro e he x hx
          by_contra hxZ
          obtain ⟨_, rfl⟩ := hF1_out c x hxZ ⟨e, he, hx⟩
          exact hN ⟨e, he, hx⟩
        have hbiU : (F1.M c).biUnion id = Z := by
          ext x; simp only [mem_biUnion, id_eq]
          exact ⟨λ ⟨e, he, hx⟩ ↦ hallZ e he hx, λ hx ↦ hF1_cov x hx c⟩
        have hcardZ : #Z = ∑ e ∈ F1.M c, #e := by
          rw [← hbiU]
          exact card_biUnion (λ e₁ h₁ e₂ h₂ hne ↦ F1.is_match c e₁ h₁ e₂ h₂ hne)
        have heven : #Z = 2 * (F1.M c).card := by
          rw [hcardZ, sum_congr rfl (λ e he ↦ F1.card_two c e he), sum_const, smul_eq_mul, mul_comm]
        omega
      exact hodd_finish F1 hF1_cov hF1_hitZ hwm (λ c v hvZ hm ↦ (hF1_out c v hvZ hm).2)
    · -- Even z ≥ 4: F1 matches 0 vertices outside Z!
      have hno_out : ∀ c : Ix 3, ∀ v, v ∉ Z → ¬ isMatched F1 c v := λ c v hvZ hm ↦
        hodd (hF1_out c v hvZ hm).1
      refine ⟨F1, hF1_cov, hF1_hitZ,
        λ v hv1 ↦ hno_out 1 v (λ hZ ↦ hZB v hZ 1 hv1),
        λ v hv0 ↦ hno_out 2 v (λ hZ ↦ hZB v hZ 0 hv0),
        λ _ v hv0 ↦ hno_out 1 v (λ hZ ↦ hZB v hZ 0 hv0),
        λ _ v hv1 ↦ hno_out 2 v (λ hZ ↦ hZB v hZ 1 hv1),
        by rw [filter_eq_empty_iff.mpr λ v hv ↦ hno_out 1 v (md.mp hv).2]; simp,
        by rw [filter_eq_empty_iff.mpr λ v hv ↦ hno_out 2 v (md.mp hv).2]; simp,
        ?_, ?_⟩
      · intro hall; have ⟨v, hv⟩ := posC.mp (by omega : 0 < (B 3 \ (B 1 ∪ B 2)).card)
        exact (hno_out 1 v (λ hZ ↦ hZB v hZ 3 (md.mp hv).1) (hall v hv)).elim
      · intro hall; have ⟨v, hv⟩ := posC.mp (by omega : 0 < (B 2 \ (B 0 ∪ B 3)).card)
        exact (hno_out 2 v (λ hZ ↦ hZB v hZ 2 (md.mp hv).1) (hall v hv)).elim

lemma solve_disjoint_m3 {n : ℕ} (B : B4 n)
    (injB : Inj B)
    (hB3 : Large B)
    (lin : Thin B)
    (h01 : Dj (B 0) (B 1)) :
    ∃ F : MatchFamily (Ω.image B) ![B 0 ∪ B 1, B 2, B 3],
      ∀ v : Ix n, 3 ≤ (∑ X ∈ ((Ω.image B).filter (λ X ↦ v ∈ X)), (#X - 1)) + cov F v := by
  let ℋ : Sys n := Ω.image B
  let S : Ix 3 → Vs n := ![B 0 ∪ B 1, B 2, B 3]
  let Z : Vs n := Ω \ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)
  let A : B4 n :=
    ![B 0 \ (B 2 ∪ B 3), B 1 \ (B 2 ∪ B 3), B 2 \ (B 0 ∪ B 1 ∪ B 3), B 3 \ (B 0 ∪ B 1 ∪ B 2)]
  let X : B4 n := λ i ↦ if #(B i) = 3 then A i else ∅
  have ⟨hZB, hZS, hfreeZ, aB, hXA, hAZ, hdA, fA, hB0_m2, hB1_m2, hB0_m3, hB1_m3, hB2_m3, hB3_m2, hB2_m01, hB3_m12, hB2_m03, hA0_pos, hA1_pos⟩ := regions B hB3 lin h01
  -- Key counting inequalities: |X 3| ≤ |A 0| + |A 1| and |X 2| ≤ |A 0| + |A 1|
  have hX3_le_A01 : (X 3).card ≤ #(A 0) + #(A 1) := by
    dsimp only [ X]
    split_ifs with h3
    · have h0 := card_sdiff_union_ge (B 0) (B 2) (B 3)
      have h1 := card_sdiff_union_ge (B 1) (B 2) (B 3)
      have hL : (B 0 ∩ B 3) ∪ (B 1 ∩ B 3) ⊆ B 3 \ A 3 := by
        intro v hv
        rcases mOr.mp hv with hv | hv
        · exact md.mpr ⟨(mb.mp hv).2, λ hA ↦ (aB 3 v hA).2 0 (by decide) (mb.mp hv).1⟩
        · exact md.mpr ⟨(mb.mp hv).2, λ hA ↦ (aB 3 v hA).2 1 (by decide) (mb.mp hv).1⟩
      have dJ : Dj (B 0 ∩ B 3) (B 1 ∩ B 3) :=
        h01.mono capL capL
      have hA3sub : A 3 ⊆ B 3 := sdiff_subset
      have hc := diffC hA3sub
      have hle : (B 0 ∩ B 3).card + (B 1 ∩ B 3).card ≤ (B 3 \ A 3).card := by
        rw [← unionC dJ]; exact monoC hL
      have := hB3 0; have := hB3 1
      have := lin 0 2 (by decide); have := lin 1 2 (by decide)
      dsimp only [A] at hc hle ⊢
      simp only [at0, at1, at3] at hc hle ⊢
      omega
    · simp
  have hX2_le_A01 : (X 2).card ≤ #(A 0) + #(A 1) := by
    dsimp only [ X]
    split_ifs with h2
    · have h0 := card_sdiff_union_ge (B 0) (B 2) (B 3)
      have h1 := card_sdiff_union_ge (B 1) (B 2) (B 3)
      have hL : (B 0 ∩ B 2) ∪ (B 1 ∩ B 2) ⊆ B 2 \ A 2 := by
        intro v hv
        rcases mOr.mp hv with hv | hv
        · exact md.mpr ⟨(mb.mp hv).2, λ hA ↦ (aB 2 v hA).2 0 (by decide) (mb.mp hv).1⟩
        · exact md.mpr ⟨(mb.mp hv).2, λ hA ↦ (aB 2 v hA).2 1 (by decide) (mb.mp hv).1⟩
      have dJ : Dj (B 0 ∩ B 2) (B 1 ∩ B 2) :=
        h01.mono capL capL
      have hA2sub : A 2 ⊆ B 2 := sdiff_subset
      have hc := diffC hA2sub
      have hle : (B 0 ∩ B 2).card + (B 1 ∩ B 2).card ≤ (B 2 \ A 2).card := by
        rw [← unionC dJ]; exact monoC hL
      have := hB3 0; have := hB3 1
      have := lin 0 3 (by decide); have := lin 1 3 (by decide)
      dsimp only [A] at hc hle ⊢
      simp only [at0, at1, at2] at hc hle ⊢
      omega
    · simp
  -- Coverage sufficiency for m = 3
  have cS : ∀ F : MatchFamily ℋ S,
      (∀ v ∈ Z, ∀ c : Ix 3, isMatched F c v) →
      (∀ i : Ix 4, ∀ v ∈ X i, 1 ≤ cov F v) →
      ∀ v : Ix n, 3 ≤ (∑ E ∈ ℋ.filter (λ E ↦ v ∈ E), (#E - 1)) + cov F v := by
    intro F hZcov hXcov v
    rw [sum_deg_four B injB v]
    by_cases hvZ : v ∈ Z
    · have := cov_eq_m_of_forall (hZcov v hvZ); omega
    · have hvU : v ∈ B 0 ∪ B 1 ∪ B 2 ∪ B 3 := by
        by_contra h; exact hvZ (md.mpr ⟨iu _, h⟩)
      have hex : ∃ i : Ix 4, v ∈ B i := by
        simp only [mOr] at hvU
        rcases hvU with ((h | h) | h) | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      have ⟨i, hvi⟩ := hex
      by_cases hex2 : ∃ j : Ix 4, j ≠ i ∧ v ∈ B j
      · have ⟨j, hji, hvj⟩ := hex2
        have hsum := sum_le_sum_of_subset
          (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0)
          (subset_univ ({i, j} : Finset (Ix 4)))
        rw [sum_pair hji.symm, if_pos hvi, if_pos hvj] at hsum
        have := hB3 i; have := hB3 j; omega
      · push Not at hex2
        have hs : #(B i) - 1 ≤ ∑ k : Ix 4, if v ∈ B k then #(B k) - 1 else 0 := by
          have := single_le_sum (f := λ k : Ix 4 => if v ∈ B k then #(B k) - 1 else 0)
            (λ _ _ ↦ Nat.zero_le _) (iu i)
          rwa [if_pos hvi] at this
        by_cases h3 : #(B i) = 3
        · have hvA : v ∈ A i := by
            fin_cases i
            · exact md.mpr ⟨hvi, by simp [hex2 2 (by decide), hex2 3 (by decide)]⟩
            · exact md.mpr ⟨hvi, by simp [hex2 2 (by decide), hex2 3 (by decide)]⟩
            · exact md.mpr ⟨hvi, by simp [hex2 0 (by decide), hex2 1 (by decide), hex2 3 (by decide)]⟩
            · exact md.mpr ⟨hvi, by simp [hex2 0 (by decide), hex2 1 (by decide), hex2 2 (by decide)]⟩
          have hvX : v ∈ X i := by dsimp only [ X]; rw [if_pos h3]; exact hvA
          have := hXcov i v hvX; omega
        · have := hB3 i; omega
  -- =========================================================================
  -- STEP 1: Build F1 covering all of Z with all 10 clean decoupling invariants!
  -- =========================================================================
  have hStep1 := disjoint_m3_step1 B hB3 lin h01
  obtain ⟨F1, hF1_Z, hF1_hitZ, hF1_M1_noB1, hF1_M2_noB0, hF1_M1_X3, hF1_M2_X2,
    hF1_M1_card, hF1_M2_card, hF1_M1_kill_X2, hF1_M2_kill_X3⟩ := hStep1
  -- =========================================================================
  -- STEP 2a: Match X3_rem into A 0 first, then A 1 in M 1 -> F2a
  -- =========================================================================
  let X3_rem := (X 3).filter (λ v ↦ cov F1 v = 0)
  have hX3_rem_notM : ∀ u ∈ X3_rem, ∀ c : Ix 3, ¬ isMatched F1 c u := λ u hu c hm ↦ by
    have := cov_ge_of_isMatched_one c hm; have := (mf.mp hu).2; omega
  have h2a_card : #X3_rem ≤ ((A 0).filter (λ v ↦ ¬ isMatched F1 1 v)).card +
                                ((A 1).filter (λ v ↦ ¬ isMatched F1 1 v)).card := by
    by_cases hne : X3_rem.Nonempty
    · have ⟨x0, hx0⟩ := hne
      have hA0_all : (A 0).filter (λ v ↦ ¬ isMatched F1 1 v) = A 0 :=
        filter_true_of_mem λ v hv ↦ hF1_M1_X3 ⟨x0, by simpa [X, A] using (mf.mp hx0).1, (mf.mp hx0).2⟩ v (aB 0 v hv).1
      have hA1_all : (A 1).filter (λ v ↦ ¬ isMatched F1 1 v) = A 1 :=
        filter_true_of_mem λ v hv ↦ hF1_M1_noB1 v (aB 1 v hv).1
      rw [hA0_all, hA1_all]
      exact le_trans (card_filter_le _ _) hX3_le_A01
    · rw [noPt.mp hne, card_empty]; exact Nat.zero_le _
  obtain ⟨F2a, h2a_mono, h2a_cov, h2a_other, h2a_only, h2a_edges, h2a_noA1, h2a_allA0⟩ :=
    matchIntoTwo F1 1 X3_rem (A 0) (A 1)
      (disjoint_of_subset_left ((filter_subset _ _).trans (hXA 3)) (hdA 3 0 (by decide)))
      (disjoint_of_subset_left ((filter_subset _ _).trans (hXA 3)) (hdA 3 1 (by decide)))
      (hdA 0 1 (by decide))
      (λ u hu v hv ↦ fA 3 u (hXA 3 (mf.mp hu).1) v ((aB 0 v hv).2 3 (by decide)))
      (λ u hu v hv ↦ fA 3 u (hXA 3 (mf.mp hu).1) v ((aB 1 v hv).2 3 (by decide)))
      (λ u hu ↦ (aB 3 u (hXA 3 (mf.mp hu).1)).2 2 (by decide))
      (λ v hv ↦ (aB 0 v hv).2 2 (by decide))
      (λ v hv ↦ (aB 1 v hv).2 2 (by decide))
      (λ u hu ↦ hX3_rem_notM u hu 1)
      (λ u hu _ _ c' he ↦ hX3_rem_notM u hu c' ⟨_, he, by simp⟩)
      (λ u hu _ _ c' he ↦ hX3_rem_notM u hu c' ⟨_, he, by simp⟩)
      h2a_card
  -- =========================================================================
  -- STEP 2b: Match X2_rem into A 1 first, then A 0 in M 2 -> F2
  -- =========================================================================
  let X2_rem := (X 2).filter (λ v ↦ cov F1 v = 0)
  have hX2_rem_notM : ∀ u ∈ X2_rem, ∀ c : Ix 3, ¬ isMatched F1 c u := λ u hu c hm ↦ by
    have := cov_ge_of_isMatched_one c hm; have := (mf.mp hu).2; omega
  have hX2_rem_notM2a : ∀ u ∈ X2_rem, ∀ c : Ix 3, ¬ isMatched F2a c u := by
    intro u hu c hm
    by_cases hc : c = 1
    · subst hc
      rcases h2a_only u hm with h1 | hX3 | hA0 | hA1
      · exact hX2_rem_notM u hu 1 h1
      · exact dL.mp (hdA 2 3 (by decide)) (hXA 2 (mf.mp hu).1) (hXA 3 (mf.mp hX3).1)
      · exact dL.mp (hdA 2 0 (by decide)) (hXA 2 (mf.mp hu).1) hA0
      · exact dL.mp (hdA 2 1 (by decide)) (hXA 2 (mf.mp hu).1) hA1
    · exact hX2_rem_notM u hu c ((h2a_other c u hc).mp hm)
  have h2b_card : #X2_rem ≤ ((A 1).filter (λ v ↦ ¬ isMatched F2a 2 v)).card +
                                ((A 0).filter (λ v ↦ ¬ isMatched F2a 2 v)).card := by
    by_cases hne : X2_rem.Nonempty
    · have ⟨x0, hx0⟩ := hne
      have hA1_all : (A 1).filter (λ v ↦ ¬ isMatched F2a 2 v) = A 1 :=
        filter_true_of_mem λ v hv hm ↦
          hF1_M2_X2 ⟨x0, by simpa [X, A] using (mf.mp hx0).1, (mf.mp hx0).2⟩ v (aB 1 v hv).1 ((h2a_other 2 v (by decide)).mp hm)
      have hA0_all : (A 0).filter (λ v ↦ ¬ isMatched F2a 2 v) = A 0 :=
        filter_true_of_mem λ v hv hm ↦
          hF1_M2_noB0 v (aB 0 v hv).1 ((h2a_other 2 v (by decide)).mp hm)
      rw [hA1_all, hA0_all, add_comm]
      exact le_trans (card_filter_le _ _) hX2_le_A01
    · rw [noPt.mp hne, card_empty]; exact Nat.zero_le _
  obtain ⟨F2, h2b_mono, h2b_cov, h2b_other, h2b_only, h2b_edges, h2b_noA0, h2b_allA1⟩ :=
    matchIntoTwo F2a 2 X2_rem (A 1) (A 0)
      (disjoint_of_subset_left ((filter_subset _ _).trans (hXA 2)) (hdA 2 1 (by decide)))
      (disjoint_of_subset_left ((filter_subset _ _).trans (hXA 2)) (hdA 2 0 (by decide)))
      (hdA 1 0 (by decide))
      (λ u hu v hv ↦ fA 2 u (hXA 2 (mf.mp hu).1) v ((aB 1 v hv).2 2 (by decide)))
      (λ u hu v hv ↦ fA 2 u (hXA 2 (mf.mp hu).1) v ((aB 0 v hv).2 2 (by decide)))
      (λ u hu ↦ (aB 2 u (hXA 2 (mf.mp hu).1)).2 3 (by decide))
      (λ v hv ↦ (aB 1 v hv).2 3 (by decide))
      (λ v hv ↦ (aB 0 v hv).2 3 (by decide))
      (λ u hu ↦ hX2_rem_notM2a u hu 2)
      (λ u hu _ _ c' he ↦ hX2_rem_notM2a u hu c' ⟨_, he, by simp⟩)
      (λ u hu _ _ c' he ↦ hX2_rem_notM2a u hu c' ⟨_, he, by simp⟩)
      h2b_card
  have hF2_mono1 : ∀ c v, isMatched F1 c v → isMatched F2 c v := λ c v h ↦ h2b_mono c v (h2a_mono c v h)
  have hF2_covX3 : ∀ v ∈ X 3, 1 ≤ cov F2 v := by
    intro v hv
    by_cases hc : cov F1 v = 0
    · exact cov_ge_of_isMatched_one 1 (h2b_mono 1 v (h2a_cov v (mf.mpr ⟨hv, hc⟩)))
    · have : cov F1 v ≤ cov F2 v := monoC λ c hc' ↦
        mf.mpr ⟨iu _, hF2_mono1 c v (mf.mp hc').2⟩
      omega
  have hF2_covX2 : ∀ v ∈ X 2, 1 ≤ cov F2 v := by
    intro v hv
    by_cases hc : cov F1 v = 0
    · exact cov_ge_of_isMatched_one 2 (h2b_cov v (mf.mpr ⟨hv, hc⟩))
    · have : cov F1 v ≤ cov F2 v := monoC λ c hc' ↦
        mf.mpr ⟨iu _, hF2_mono1 c v (mf.mp hc').2⟩
      omega
  -- =========================================================================
  -- STEP 3a: Pair min(|U0|, |U1|) vertices of U0 with U1 in M 1 -> F3
  -- =========================================================================
  let U0 := (X 0).filter (λ v ↦ cov F2 v = 0)
  let U1 := (X 1).filter (λ v ↦ cov F2 v = 0)
  have hU0_notM : ∀ u ∈ U0, ∀ c : Ix 3, ¬ isMatched F2 c u := λ u hu c hm ↦ by
    have := cov_ge_of_isMatched_one c hm; have := (mf.mp hu).2; omega
  have hU1_notM : ∀ v ∈ U1, ∀ c : Ix 3, ¬ isMatched F2 c v := λ v hv c hm ↦ by
    have := cov_ge_of_isMatched_one c hm; have := (mf.mp hv).2; omega
  let k := min #U0 #U1
  have ⟨U0p, hU0p_sub, hU0p_card⟩ := exists_subset_card_eq (Nat.min_le_left #U0 #U1)
  have hU1_filt : U1.filter (λ v ↦ ¬ isMatched F2 1 v) = U1 :=
    filter_true_of_mem λ v hv ↦ hU1_notM v hv 1
  obtain ⟨F3, h3_mono, h3_covU0p, h3_other, h3_only, h3_edges, h3_remU1⟩ :=
    matchInto F2 1 U0p U1
      ((hdA 0 1 (by decide)).mono (hU0p_sub.trans ((filter_subset _ _).trans (hXA 0)))
        ((filter_subset _ _).trans (hXA 1)))
      (λ u hu v hv ↦ fA 0 u (hXA 0 (mf.mp (hU0p_sub hu)).1) v
        ((aB 1 v (hXA 1 (mf.mp hv).1)).2 0 (by decide)))
      (λ u hu ↦ (aB 0 u (hXA 0 (mf.mp (hU0p_sub hu)).1)).2 2 (by decide))
      (λ v hv ↦ (aB 1 v (hXA 1 (mf.mp hv).1)).2 2 (by decide))
      (λ u hu ↦ hU0_notM u (hU0p_sub hu) 1)
      (λ u hu _ _ c' he ↦ hU0_notM u (hU0p_sub hu) c' ⟨_, he, by simp⟩)
      (by rw [hU1_filt, hU0p_card]; exact Nat.min_le_right _ _)
  let R0 := U0 \ U0p
  let R1 := U1.filter (λ v ↦ ¬ isMatched F3 1 v)
  have hR0_card : #R0 + k = #U0 := by
    rw [show k = #U0p from hU0p_card.symm]; exact diffC hU0p_sub
  have hR1_card : #R1 + k = #U1 := by
    rw [hU1_filt, hU0p_card] at h3_remU1; exact h3_remU1
  have hR0_notM : ∀ u ∈ R0, ∀ c : Ix 3, ¬ isMatched F3 c u := by
    intro u hu c hm
    by_cases hc : c = 1
    · subst hc
      rcases h3_only u hm with h2 | hU0p | hU1
      · exact hU0_notM u (md.mp hu).1 1 h2
      · exact (md.mp hu).2 hU0p
      · exact dL.mp (hdA 0 1 (by decide))
          (hXA 0 (mf.mp (md.mp hu).1).1) (hXA 1 (mf.mp hU1).1)
    · exact hU0_notM u (md.mp hu).1 c ((h3_other c u hc).mp hm)
  have hR1_notM : ∀ v ∈ R1, ∀ c : Ix 3, ¬ isMatched F3 c v := by
    intro v hv c hm
    by_cases hc : c = 1
    · subst hc; exact (mf.mp hv).2 hm
    · exact hU1_notM v (mf.mp hv).1 c ((h3_other c v hc).mp hm)
  -- Helper: any extension F' of F3 that covers R0 and R1 finishes the whole theorem!
  have hfinish : ∀ F' : MatchFamily ℋ S,
      (∀ c v, isMatched F3 c v → isMatched F' c v) →
      (∀ u ∈ R0, 1 ≤ cov F' u) →
      (∀ v ∈ R1, 1 ≤ cov F' v) →
      ∃ F : MatchFamily ℋ S,
        ∀ v : Ix n, 3 ≤ (∑ E ∈ ℋ.filter (λ E ↦ v ∈ E), (#E - 1)) + cov F v := by
    intro F' hF'_mono hR0cov hR1cov
    have hmono2 : ∀ c v, isMatched F2 c v → isMatched F' c v := λ c v h ↦ hF'_mono c v (h3_mono c v h)
    have hcov2_le : ∀ v, cov F2 v ≤ cov F' v := λ v ↦
      monoC λ c hc ↦ mf.mpr ⟨iu _, hmono2 c v (mf.mp hc).2⟩
    refine ⟨F', cS F' (λ v hv c ↦ hmono2 c v (hF2_mono1 c v (hF1_Z v hv c))) ?_⟩
    intro i v hv
    fin_cases i
    · by_cases h0 : cov F2 v = 0
      · have hvU0 : v ∈ U0 := mf.mpr ⟨hv, h0⟩
        by_cases hvp : v ∈ U0p
        · exact cov_ge_of_isMatched_one 1 (hF'_mono 1 v (h3_covU0p v hvp))
        · exact hR0cov v (md.mpr ⟨hvU0, hvp⟩)
      · have := hcov2_le v; omega
    · by_cases h0 : cov F2 v = 0
      · have hvU1 : v ∈ U1 := mf.mpr ⟨hv, h0⟩
        by_cases hm3 : isMatched F3 1 v
        · exact cov_ge_of_isMatched_one 1 (hF'_mono 1 v hm3)
        · exact hR1cov v (mf.mpr ⟨hvU1, hm3⟩)
      · have := hcov2_le v; omega
    · exact le_trans (hF2_covX2 v hv) (hcov2_le v)
    · exact le_trans (hF2_covX3 v hv) (hcov2_le v)
  -- =========================================================================
  -- STEP 3b: Finish R0 (if R0 ≠ ∅) or R1 (if R1 ≠ ∅)
  -- =========================================================================
  by_cases hR0ne : R0.Nonempty
  · have hR1eq : R1 = ∅ := card_eq_zero.mp (by have := posC.mpr hR0ne; dsimp only [k] at hR0_card hR1_card; omega)
    let P1 := (B 1 ∪ B 3) \ (B 0 ∪ B 2)
    have hU0ne : U0.Nonempty := hR0ne.mono sdiff_subset
    -- Since U0 ≠ ∅, some v ∈ A 0 is free in F2a color 1, so Step 2a touched 0 vertices of A 1 (hence B 1) in M 1!
    have hB1_free_F2 : ∀ v ∈ B 1, ¬ isMatched F2 1 v := by
      intro v hv1 hm
      have hm2a : isMatched F2a 1 v := (h2b_other 1 v (by decide)).mp hm
      rcases h2a_only v hm2a with h1 | hX3 | hA0 | hA1
      · exact hF1_M1_noB1 v hv1 h1
      · exact (aB 3 v (hXA 3 (mf.mp hX3).1)).2 1 (by decide) hv1
      · exact (aB 0 v hA0).2 1 (by decide) hv1
      · have ⟨u0, hu0⟩ := hU0ne
        have hu0_free2a : ¬ isMatched F2a 1 u0 := λ h ↦ hU0_notM u0 hu0 1 (h2b_mono 1 u0 h)
        exact hF1_M1_noB1 v hv1 ((h2a_noA1 ⟨u0, hXA 0 (mf.mp hu0).1, hu0_free2a⟩ v hA1).mp hm2a)
    -- Every matched vertex of B 1 \ B 2 in F3 color 1 is in U1!
    have hB1m2_free_card : (B 1 \ B 2).card - #U1 ≤ (P1.filter (λ v ↦ ¬ isMatched F3 1 v)).card := by
      have hsub1 : (B 1 \ B 2) \ U1 ⊆ P1.filter (λ v ↦ ¬ isMatched F3 1 v) := by
        intro v hv
        have ⟨hv12, hvU1⟩ := md.mp hv
        have ⟨hv1, hv2⟩ := md.mp hv12
        refine mf.mpr ⟨md.mpr ⟨inL _ hv1,
          by simp [dR.mp h01 hv1, hv2]⟩, λ hm ↦ ?_⟩
        rcases h3_only v hm with h2 | hU0p | hU1
        · exact hB1_free_F2 v hv1 h2
        · exact (aB 0 v (hXA 0 (mf.mp (hU0p_sub hU0p)).1)).2 1 (by decide) hv1
        · exact hvU1 hU1
      have hU1_sub : U1 ⊆ B 1 \ B 2 := λ v hv ↦
        md.mpr ⟨(aB 1 v (hXA 1 (mf.mp hv).1)).1,
          (aB 1 v (hXA 1 (mf.mp hv).1)).2 2 (by decide)⟩
      calc (B 1 \ B 2).card - #U1 = ((B 1 \ B 2) \ U1).card := (card_sdiff_of_subset hU1_sub).symm
        _ ≤ (P1.filter (λ v ↦ ¬ isMatched F3 1 v)).card := monoC hsub1
    -- Match R0a (of size min |R0| |free(P1)|) into P1 in color 1
    let t := min #R0 (P1.filter (λ v ↦ ¬ isMatched F3 1 v)).card
    have ⟨R0a, hR0a_sub, hR0a_card⟩ := exists_subset_card_eq (Nat.min_le_left #R0 (P1.filter (λ v ↦ ¬ isMatched F3 1 v)).card)
    obtain ⟨F4, h4_mono, h4_cov, h4_other, h4_only, _, h4_rem⟩ :=
      matchInto F3 1 R0a P1
        (dL.mpr λ u hu hP1 ↦ (md.mp hP1).2 (inL _ (aB 0 u (hXA 0 (mf.mp (md.mp (hR0a_sub hu)).1).1)).1))
        (λ u hu v hv ↦ fA 0 u (hXA 0 (mf.mp (md.mp (hR0a_sub hu)).1).1) v
          (λ h0 ↦ (md.mp hv).2 (inL _ h0)))
        (λ u hu ↦ (aB 0 u (hXA 0 (mf.mp (md.mp (hR0a_sub hu)).1).1)).2 2 (by decide))
        (λ v hv h2 ↦ (md.mp hv).2 (inR _ h2))
        (λ u hu ↦ hR0_notM u (hR0a_sub hu) 1)
        (λ u hu _ _ c' he ↦ hR0_notM u (hR0a_sub hu) c' ⟨_, he, by simp⟩)
        (by rw [hR0a_card]; exact Nat.min_le_right _ _)
    let R0b := R0 \ R0a
    by_cases hR0b_emp : R0b = ∅
    · refine hfinish F4 h4_mono ?_ (by rw [hR1eq]; simp)
      intro u hu
      have hu' : u ∈ R0a := by by_contra h; exact outZero u (hR0b_emp ▸ md.mpr ⟨hu, h⟩)
      exact cov_ge_of_isMatched_one 1 (h4_cov u hu')
    · -- R0b is nonempty! Show |R0b| = 1, |U0| = 3, |B1 \ B2| = 2, X3_rem = ∅, X2_rem = ∅,
      -- and find free w ∈ (B 1 ∪ B 2) \ (B 0 ∪ B 3) in M 2!
      have hR0b_pos : 0 < #R0b := posC.mpr (nonempty_iff_ne_empty.mpr hR0b_emp)
      have hR0ab : #R0b + #R0a = #R0 := diffC hR0a_sub
      have hU0_le3 : #U0 ≤ 3 := by
        have ⟨u0, hu0⟩ := hU0ne
        have hB0_3 : #(B 0) = 3 := by
          have hx := (mf.mp hu0).1; dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero u0 hx).elim
        calc #U0 ≤ #(B 0) := monoC λ v hv ↦ (aB 0 v (hXA 0 (mf.mp hv).1)).1
          _ = 3 := hB0_3
      have hU0_eq3 : #U0 = 3 := by dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      have hB1m2_eq2 : (B 1 \ B 2).card = 2 := by dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      have hR0b_eq1 : #R0b = 1 := by dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      have hP1free_eq : (P1.filter (λ v ↦ ¬ isMatched F3 1 v)).card = (B 1 \ B 2).card - #U1 := by
        dsimp only [k, t] at hR0_card hR1_card hR0a_card; omega
      have ⟨u_last, hR0b_eq⟩ := card_eq_one.mp hR0b_eq1
      have hul_R0 : u_last ∈ R0 := (md.mp (hR0b_eq ▸ mem_singleton_self u_last)).1
      have hul_notR0a : u_last ∉ R0a := (md.mp (hR0b_eq ▸ mem_singleton_self u_last)).2
      have hB0_3 : #(B 0) = 3 := by
        have ⟨u0, hu0⟩ := hU0ne
        have hx := (mf.mp hu0).1; dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero u0 hx).elim
      have hU0_eq_A0 : U0 = A 0 := eq_of_subset_of_card_le ((filter_subset _ _).trans (hXA 0)) (by
        have : #(A 0) ≤ #(B 0) := monoC sdiff_subset; omega)
      have hA0_eq_B0 : A 0 = B 0 := eq_of_subset_of_card_le sdiff_subset (by rw [← hU0_eq_A0]; omega)
      have h02_disj : Dj (B 0) (B 2) := dL.mpr λ v hv0 ↦
        (aB 0 v (show v ∈ A 0 from hA0_eq_B0.symm ▸ hv0)).2 2 (by decide)
      have h03_disj : Dj (B 0) (B 3) := dL.mpr λ v hv0 ↦
        (aB 0 v (show v ∈ A 0 from hA0_eq_B0.symm ▸ hv0)).2 3 (by decide)
      -- Since ALL of A 0 = U0 is free in F2a color 1, Step 2a had X3_rem = ∅!
      have hX3_rem_emp : X3_rem = ∅ :=
        h2a_allA0 (λ v hv h ↦ hU0_notM v (hU0_eq_A0.symm ▸ hv) 1 (h2b_mono 1 v h)) (posC.mp hA0_pos)
      -- Therefore ALL vertices of B 3 \ (B 1 ∪ B 2) are matched in F1 color 1!
      have hB3m12_all_F1 : ∀ v ∈ B 3 \ (B 1 ∪ B 2), isMatched F1 1 v := by
        intro v hv
        by_contra hN
        have hvP1 : v ∈ P1 := md.mpr ⟨inR _ (md.mp hv).1, by
          simp only [mOr, not_or]
          exact ⟨dR.mp h03_disj (md.mp hv).1, (not_or.mp (by simpa [mOr] using (md.mp hv).2)).2⟩⟩
        have hvnotB1 : v ∉ B 1 := (not_or.mp (by simpa [mOr] using (md.mp hv).2)).1
        have hvfree3 : ¬ isMatched F3 1 v := by
          intro hm3
          rcases h3_only v hm3 with hm2 | hU0p | hU1
          · have hm2a := (h2b_other 1 v (by decide)).mp hm2
            have ⟨e, he, hve⟩ := hm2a
            rcases h2a_edges 1 e he with h1 | ⟨_, u, hu, _, _, _⟩
            · exact hN ⟨e, h1, hve⟩
            · rw [hX3_rem_emp] at hu; exact outZero u hu
          · exact dL.mp h03_disj (aB 0 v (hXA 0 (mf.mp (hU0p_sub hU0p)).1)).1 (md.mp hv).1
          · exact hvnotB1 (aB 1 v (hXA 1 (mf.mp hU1).1)).1
        have hL : insert v ((B 1 \ B 2) \ U1) ⊆ P1.filter (λ x ↦ ¬ isMatched F3 1 x) := by
          refine insert_subset (mf.mpr ⟨hvP1, hvfree3⟩) ?_
          intro x hx
          have ⟨hx12, hxU1⟩ := md.mp hx
          have ⟨hx1, hx2⟩ := md.mp hx12
          refine mf.mpr ⟨md.mpr ⟨inL _ hx1,
            by simp [dR.mp h01 hx1, hx2]⟩, λ hm ↦ ?_⟩
          rcases h3_only x hm with h2 | hU0p | hU1
          · exact hB1_free_F2 x hx1 h2
          · exact (aB 0 x (hXA 0 (mf.mp (hU0p_sub hU0p)).1)).2 1 (by decide) hx1
          · exact hxU1 hU1
        have hvnot : v ∉ (B 1 \ B 2) \ U1 := λ h ↦ hvnotB1 (md.mp (md.mp h).1).1
        have hU1_sub : U1 ⊆ B 1 \ B 2 := λ x hx ↦
          md.mpr ⟨(aB 1 x (hXA 1 (mf.mp hx).1)).1,
            (aB 1 x (hXA 1 (mf.mp hx).1)).2 2 (by decide)⟩
        have hc := monoC hL
        rw [insC hvnot, card_sdiff_of_subset hU1_sub] at hc
        omega
      -- Since |B 1 \ B 2| = 2 and |B 1| ≥ 3, (B 1 ∩ B 2).Nonempty!
      have h12_ne : (B 1 ∩ B 2).Nonempty := posC.mp (by
        have := partC (B 1) (B 2); have := hB3 1; omega)
      -- By hF1_M1_kill_X2, ALL of X 2 was ALREADY covered in F1, so X2_rem = ∅!
      have hX2_rem_emp : X2_rem = ∅ := filter_eq_empty_iff.mpr λ x hx h0 ↦ by
        have := hF1_M1_kill_X2 hB3m12_all_F1 h12_ne x hx; omega
      -- Therefore M 2 in F4 equals M 2 in F1!
      have hM2_same : ∀ v, isMatched F4 2 v ↔ isMatched F1 2 v := by
        intro v
        rw [h4_other 2 v (by decide), h3_other 2 v (by decide)]
        constructor
        · intro hm2
          have ⟨e, he, hve⟩ := hm2
          rcases h2b_edges 2 e he with h2a | ⟨_, u, hu, _, _, _⟩
          · exact (h2a_other 2 v (by decide)).mp ⟨e, h2a, hve⟩
          · rw [hX2_rem_emp] at hu; exact (outZero u hu).elim
        · exact hF2_mono1 2 v
      -- Now (B 1 ∪ B 2) \ B 3 has size ≥ 3, while F1 matched ≤ 2 non-Z vertices in M 2!
      let C2 := (B 1 ∪ B 2) \ B 3
      have hC2_card : 3 ≤ #C2 := by
        have heq : C2 = (B 1 \ B 3) ∪ (B 2 \ B 3) := union_sdiff_distrib (B 1) (B 2) (B 3)
        have hcu := card_union_add_card_inter (B 1 \ B 3) (B 2 \ B 3)
        have hinter : ((B 1 \ B 3) ∩ (B 2 \ B 3)).card ≤ (B 1 ∩ B 2).card :=
          monoC λ x hx ↦ mb.mpr ⟨(md.mp (mb.mp hx).1).1, (md.mp (mb.mp hx).2).1⟩
        have := lin 1 2 (by decide)
        rw [heq]; omega
      have hC2_sub_nonZ : C2 ⊆ Ω \ Z := λ v hv ↦ md.mpr ⟨iu _, λ hZ ↦ by
        rcases mOr.mp (md.mp hv).1 with h1 | h2
        · exact hZB v hZ 1 h1
        · exact hZB v hZ 2 h2⟩
      have hfree_pos : 0 < (C2.filter (λ v ↦ ¬ isMatched F1 2 v)).card := by
        have h1 := card_filter_add_card_filter_not (s := C2) (p := λ v ↦ isMatched F1 2 v)
        have h2 : (C2.filter (λ v ↦ isMatched F1 2 v)).card ≤ ((Ω \ Z).filter (λ v ↦ isMatched F1 2 v)).card :=
          monoC (filter_subset_filter _ hC2_sub_nonZ)
        dsimp only [Z] at h2; omega
      have ⟨w, hw⟩ := posC.mp hfree_pos
      have hwC2 : w ∈ C2 := (mf.mp hw).1
      have hw_free4 : ¬ isMatched F4 2 w := λ hm ↦ (mf.mp hw).2 ((hM2_same w).mp hm)
      have hw_notB0 : w ∉ B 0 := λ h0 ↦ by
        rcases mOr.mp (md.mp hwC2).1 with h1 | h2
        · exact dL.mp h01 h0 h1
        · exact dL.mp h02_disj h0 h2
      have hul_A0 : u_last ∈ A 0 := hXA 0 (mf.mp (md.mp hul_R0).1).1
      have hul_free4 : ∀ c : Ix 3, ¬ isMatched F4 c u_last := by
        intro c hm
        by_cases hc : c = 1
        · subst hc
          rcases h4_only u_last hm with h3 | hR0a | hP1
          · exact hR0_notM u_last hul_R0 1 h3
          · exact hul_notR0a hR0a
          · exact (md.mp hP1).2 (inL _ (aB 0 u_last hul_A0).1)
        · exact hR0_notM u_last hul_R0 c ((h4_other c u_last hc).mp hm)
      let F5 := addEdge F4 2 u_last w
        (λ h ↦ hw_notB0 (h ▸ (aB 0 u_last hul_A0).1))
        (fA 0 u_last hul_A0 w hw_notB0)
        ((aB 0 u_last hul_A0).2 3 (by decide))
        (md.mp hwC2).2
        (hul_free4 2) hw_free4
        (λ c' he ↦ hul_free4 c' ⟨_, he, by simp⟩)
      refine hfinish F5 (λ c v h ↦ (isMatched_addEdge_iff ..).mpr (Or.inl (h4_mono c v h))) ?_ (by rw [hR1eq]; simp)
      intro u hu
      by_cases hua : u ∈ R0a
      · exact cov_ge_of_isMatched_one 1 ((isMatched_addEdge_iff ..).mpr (Or.inl (h4_cov u hua)))
      · have heq : u = u_last := m1.mp (hR0b_eq ▸ md.mpr ⟨hu, hua⟩)
        subst heq
        exact cov_ge_of_isMatched_one 2 ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
  · -- R0 = ∅!
    have hR0eq : R0 = ∅ := noPt.mp hR0ne
    by_cases hR1ne : R1.Nonempty
    · -- Symmetric case: R1 ≠ ∅ (and R0 = ∅, so U0p = U0, k = |U0| < |U1|)
      let P2 := (B 0 ∪ B 2) \ (B 1 ∪ B 3)
      have hU1ne : U1.Nonempty := hR1ne.mono (filter_subset _ _)
      -- Since U1 ≠ ∅, some v ∈ A 1 is free in F2 color 2, so Step 2b touched 0 vertices of A 0 (hence B 0) in M 2!
      have hB0_free_F2 : ∀ v ∈ B 0, ¬ isMatched F2 2 v := by
        intro v hv0 hm
        rcases h2b_only v hm with h2a | hX2 | hA1 | hA0
        · exact hF1_M2_noB0 v hv0 ((h2a_other 2 v (by decide)).mp h2a)
        · exact (aB 2 v (hXA 2 (mf.mp hX2).1)).2 0 (by decide) hv0
        · exact (aB 1 v hA1).2 0 (by decide) hv0
        · have ⟨u1, hu1⟩ := hU1ne
          have h2a := (h2b_noA0 ⟨u1, hXA 1 (mf.mp hu1).1, hU1_notM u1 hu1 2⟩ v hA0).mp hm
          exact hF1_M2_noB0 v hv0 ((h2a_other 2 v (by decide)).mp h2a)
      have hB0_free_F3 : ∀ v ∈ B 0, ¬ isMatched F3 2 v := λ v hv0 hm ↦
        hB0_free_F2 v hv0 ((h3_other 2 v (by decide)).mp hm)
      have hB0m3_free_card : (B 0 \ B 3).card ≤ (P2.filter (λ v ↦ ¬ isMatched F3 2 v)).card := by
        apply monoC
        intro v hv
        have ⟨hv0, hv3⟩ := md.mp hv
        exact mf.mpr ⟨md.mpr ⟨inL _ hv0,
          by simp [dL.mp h01 hv0, hv3]⟩, hB0_free_F3 v hv0⟩
      -- Match R1a (of size min |R1| |free(P2)|) into P2 in color 2
      let t := min #R1 (P2.filter (λ v ↦ ¬ isMatched F3 2 v)).card
      have ⟨R1a, hR1a_sub, hR1a_card⟩ := exists_subset_card_eq (Nat.min_le_left #R1 (P2.filter (λ v ↦ ¬ isMatched F3 2 v)).card)
      obtain ⟨F4, h4_mono, h4_cov, h4_other, h4_only, _, _⟩ :=
        matchInto F3 2 R1a P2
          (dL.mpr λ u hu hP2 ↦ (md.mp hP2).2 (inL _ (aB 1 u (hXA 1 (mf.mp (mf.mp (hR1a_sub hu)).1).1)).1))
          (λ u hu v hv ↦ fA 1 u (hXA 1 (mf.mp (mf.mp (hR1a_sub hu)).1).1) v
            (λ h1 ↦ (md.mp hv).2 (inL _ h1)))
          (λ u hu ↦ (aB 1 u (hXA 1 (mf.mp (mf.mp (hR1a_sub hu)).1).1)).2 3 (by decide))
          (λ v hv h3 ↦ (md.mp hv).2 (inR _ h3))
          (λ u hu ↦ hR1_notM u (hR1a_sub hu) 2)
          (λ u hu _ _ c' he ↦ hR1_notM u (hR1a_sub hu) c' ⟨_, he, by simp⟩)
          (by rw [hR1a_card]; exact Nat.min_le_right _ _)
      let R1b := R1 \ R1a
      by_cases hR1b_emp : R1b = ∅
      · refine hfinish F4 h4_mono (by rw [hR0eq]; simp) ?_
        intro v hv
        have hv' : v ∈ R1a := by by_contra h; exact outZero v (hR1b_emp ▸ md.mpr ⟨hv, h⟩)
        exact cov_ge_of_isMatched_one 2 (h4_cov v hv')
      · -- R1b nonempty! Forces |U1| = 3, U0 = ∅, |B0 \ B3| = 2, X2_rem = ∅, X3_rem = ∅!
        have hR1b_pos : 0 < #R1b := posC.mpr (nonempty_iff_ne_empty.mpr hR1b_emp)
        have hR1ab : #R1b + #R1a = #R1 := diffC hR1a_sub
        have hU1_le3 : #U1 ≤ 3 := by
          have ⟨u1, hu1⟩ := hU1ne
          have hB1_3 : #(B 1) = 3 := by
            have hx := (mf.mp hu1).1; dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero u1 hx).elim
          calc #U1 ≤ #(B 1) := monoC λ v hv ↦ (aB 1 v (hXA 1 (mf.mp hv).1)).1
            _ = 3 := hB1_3
        have hU1_eq3 : #U1 = 3 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hU0_eq0 : #U0 = 0 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hU0p_emp : U0p = ∅ := card_eq_zero.mp (by omega)
        have hB0m3_eq2 : (B 0 \ B 3).card = 2 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hR1b_eq1 : #R1b = 1 := by dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have hP2free_eq : (P2.filter (λ v ↦ ¬ isMatched F3 2 v)).card = (B 0 \ B 3).card := by
          dsimp only [k, t] at hR0_card hR1_card hR1a_card; omega
        have ⟨v_last, hR1b_eq⟩ := card_eq_one.mp hR1b_eq1
        have hvl_R1 : v_last ∈ R1 := (md.mp (hR1b_eq ▸ mem_singleton_self v_last)).1
        have hvl_notR1a : v_last ∉ R1a := (md.mp (hR1b_eq ▸ mem_singleton_self v_last)).2
        have hB1_3 : #(B 1) = 3 := by
          have ⟨u1, hu1⟩ := hU1ne
          have hx := (mf.mp hu1).1; dsimp only [ X] at hx; split_ifs at hx with h; exact h; exact (outZero u1 hx).elim
        have hU1_eq_A1 : U1 = A 1 := eq_of_subset_of_card_le ((filter_subset _ _).trans (hXA 1)) (by
          have : #(A 1) ≤ #(B 1) := monoC sdiff_subset; omega)
        have hA1_eq_B1 : A 1 = B 1 := eq_of_subset_of_card_le sdiff_subset (by rw [← hU1_eq_A1]; omega)
        have h12_disj : Dj (B 1) (B 2) := dL.mpr λ v hv1 ↦
          (aB 1 v (show v ∈ A 1 from hA1_eq_B1.symm ▸ hv1)).2 2 (by decide)
        have h13_disj : Dj (B 1) (B 3) := dL.mpr λ v hv1 ↦
          (aB 1 v (show v ∈ A 1 from hA1_eq_B1.symm ▸ hv1)).2 3 (by decide)
        -- Since ALL of A 1 = U1 is free in F2 color 2, Step 2b had X2_rem = ∅!
        have hX2_rem_emp : X2_rem = ∅ :=
          h2b_allA1 (λ v hv ↦ hU1_notM v (hU1_eq_A1.symm ▸ hv) 2) (posC.mp hA1_pos)
        -- Therefore ALL vertices of B 2 \ (B 0 ∪ B 3) are matched in F1 color 2!
        have hB2m03_all_F1 : ∀ v ∈ B 2 \ (B 0 ∪ B 3), isMatched F1 2 v := by
          intro v hv
          by_contra hN
          have hvP2 : v ∈ P2 := md.mpr ⟨inR _ (md.mp hv).1, by
            simp only [mOr, not_or]
            exact ⟨dR.mp h12_disj (md.mp hv).1, (not_or.mp (by simpa [mOr] using (md.mp hv).2)).2⟩⟩
          have hvnotB0 : v ∉ B 0 := (not_or.mp (by simpa [mOr] using (md.mp hv).2)).1
          have hvfree3 : ¬ isMatched F3 2 v := by
            intro hm3
            have hm2 := (h3_other 2 v (by decide)).mp hm3
            have ⟨e, he, hve⟩ := hm2
            rcases h2b_edges 2 e he with h2a | ⟨_, u, hu, _, _, _⟩
            · exact hN ((h2a_other 2 v (by decide)).mp ⟨e, h2a, hve⟩)
            · rw [hX2_rem_emp] at hu; exact outZero u hu
          have hL : insert v (B 0 \ B 3) ⊆ P2.filter (λ x ↦ ¬ isMatched F3 2 x) := by
            refine insert_subset (mf.mpr ⟨hvP2, hvfree3⟩) ?_
            intro x hx
            have ⟨hx0, hx3⟩ := md.mp hx
            exact mf.mpr ⟨md.mpr ⟨inL _ hx0,
              by simp [dL.mp h01 hx0, hx3]⟩, hB0_free_F3 x hx0⟩
          have hvnot : v ∉ B 0 \ B 3 := λ h ↦ hvnotB0 (md.mp h).1
          have hc := monoC hL
          rw [insC hvnot] at hc
          omega
        -- Since |B 0 \ B 3| = 2 and |B 0| ≥ 3, (B 0 ∩ B 3).Nonempty!
        have h03_ne : (B 0 ∩ B 3).Nonempty := posC.mp (by
          have := partC (B 0) (B 3); have := hB3 0; omega)
        -- By hF1_M2_kill_X3, ALL of X 3 was ALREADY covered in F1, so X3_rem = ∅!
        have hX3_rem_emp : X3_rem = ∅ := filter_eq_empty_iff.mpr λ x hx h0 ↦ by
          have := hF1_M2_kill_X3 hB2m03_all_F1 h03_ne x hx; omega
        -- Therefore M 1 in F4 equals M 1 in F1 (since X3_rem = ∅ and U0p = ∅)!
        have hM1_same : ∀ v, isMatched F4 1 v ↔ isMatched F1 1 v := by
          intro v
          rw [h4_other 1 v (by decide)]
          constructor
          · intro hm3
            have ⟨e, he, hve⟩ := hm3
            rcases h3_edges 1 e he with h2 | ⟨_, u, hu, _, _, _⟩
            · have hm2a := (h2b_other 1 v (by decide)).mp ⟨e, h2, hve⟩
              have ⟨e', he', hve'⟩ := hm2a
              rcases h2a_edges 1 e' he' with h1 | ⟨_, u, hu, _, _, _⟩
              · exact ⟨e', h1, hve'⟩
              · rw [hX3_rem_emp] at hu; exact (outZero u hu).elim
            · rw [hU0p_emp] at hu; exact (outZero u hu).elim
          · exact λ h ↦ h3_mono 1 v (hF2_mono1 1 v h)
        -- Now (B 0 ∪ B 3) \ B 2 has size ≥ 3, while F1 matched ≤ 2 non-Z vertices in M 1!
        let C1 := (B 0 ∪ B 3) \ B 2
        have hC1_card : 3 ≤ #C1 := by
          have heq : C1 = (B 0 \ B 2) ∪ (B 3 \ B 2) := union_sdiff_distrib (B 0) (B 3) (B 2)
          have hcu := card_union_add_card_inter (B 0 \ B 2) (B 3 \ B 2)
          have hinter : ((B 0 \ B 2) ∩ (B 3 \ B 2)).card ≤ (B 0 ∩ B 3).card :=
            monoC λ x hx ↦ mb.mpr ⟨(md.mp (mb.mp hx).1).1, (md.mp (mb.mp hx).2).1⟩
          have := lin 0 3 (by decide)
          rw [heq]; omega
        have hC1_sub_nonZ : C1 ⊆ Ω \ Z := λ v hv ↦ md.mpr ⟨iu _, λ hZ ↦ by
          rcases mOr.mp (md.mp hv).1 with h0 | h3
          · exact hZB v hZ 0 h0
          · exact hZB v hZ 3 h3⟩
        have hfree_pos : 0 < (C1.filter (λ v ↦ ¬ isMatched F1 1 v)).card := by
          have h1 := card_filter_add_card_filter_not (s := C1) (p := λ v ↦ isMatched F1 1 v)
          have h2 : (C1.filter (λ v ↦ isMatched F1 1 v)).card ≤ ((Ω \ Z).filter (λ v ↦ isMatched F1 1 v)).card :=
            monoC (filter_subset_filter _ hC1_sub_nonZ)
          dsimp only [Z] at h2; omega
        have ⟨w, hw⟩ := posC.mp hfree_pos
        have hwC1 : w ∈ C1 := (mf.mp hw).1
        have hw_free4 : ¬ isMatched F4 1 w := λ hm ↦ (mf.mp hw).2 ((hM1_same w).mp hm)
        have hw_notB1 : w ∉ B 1 := λ h1 ↦ by
          rcases mOr.mp (md.mp hwC1).1 with h0 | h3
          · exact dL.mp h01 h0 h1
          · exact dL.mp h13_disj h1 h3
        have hvl_A1 : v_last ∈ A 1 := hXA 1 (mf.mp (mf.mp hvl_R1).1).1
        have hvl_free4 : ∀ c : Ix 3, ¬ isMatched F4 c v_last := by
          intro c hm
          by_cases hc : c = 2
          · subst hc
            rcases h4_only v_last hm with h3 | hR1a | hP2
            · exact hR1_notM v_last hvl_R1 2 h3
            · exact hvl_notR1a hR1a
            · exact (md.mp hP2).2 (inL _ (aB 1 v_last hvl_A1).1)
          · exact hR1_notM v_last hvl_R1 c ((h4_other c v_last hc).mp hm)
        let F5 := addEdge F4 1 v_last w
          (λ h ↦ hw_notB1 (h ▸ (aB 1 v_last hvl_A1).1))
          (fA 1 v_last hvl_A1 w hw_notB1)
          ((aB 1 v_last hvl_A1).2 2 (by decide))
          (md.mp hwC1).2
          (hvl_free4 1) hw_free4
          (λ c' he ↦ hvl_free4 c' ⟨_, he, by simp⟩)
        refine hfinish F5 (λ c v h ↦ (isMatched_addEdge_iff ..).mpr (Or.inl (h4_mono c v h))) (by rw [hR0eq]; simp) ?_
        intro v hv
        by_cases hva : v ∈ R1a
        · exact cov_ge_of_isMatched_one 2 ((isMatched_addEdge_iff ..).mpr (Or.inl (h4_cov v hva)))
        · have heq : v = v_last := m1.mp (hR1b_eq ▸ md.mpr ⟨hv, hva⟩)
          subst heq
          exact cov_ge_of_isMatched_one 1 ((isMatched_addEdge_iff ..).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    · -- Both R0 = ∅ and R1 = ∅: F3 already covers everything!
      have hR1eq : R1 = ∅ := noPt.mp hR1ne
      exact hfinish F3 (λ _ _ h ↦ h) (by rw [hR0eq]; simp) (by rw [hR1eq]; simp)

end DisjointPairM3

end E19H2Proof

open E19H2Proof Finset in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1.H2 := by
  intro n L b hsize hlin _hcov hcard4 hb hb3 _hmax _hdef _hn _hd

  let ℋ := L.filter (λ a ↦ 3 ≤ #a)
  obtain ⟨B0, B1, B2, B3, h01, h02, h03, h12, h13, h23, hHeq⟩ :=
    E19H2Proof.exists_four_of_card_eq_four hcard4
  let B : B4 n := ![B0, B1, B2, B3]
  have injB : Inj B := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [B] at hij <;> first
      | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim
      | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h12 hij).elim | exact (h12 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim
      | exact (h23 hij).elim | exact (h23 hij.symm).elim
  have hHimg : Ω.image B = ℋ := by
    dsimp only [ℋ]; rw [hHeq]; ext X
    simp only [mi, iu, true_and, mI, m1]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [B]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hBmem : ∀ i : Ix 4, B i ∈ ℋ := λ i ↦ hHimg ▸ mem_image_of_mem B (iu i)
  have hBL : ∀ i : Ix 4, B i ∈ L := λ i ↦ (mf.mp (hBmem i)).1
  have hB3 : ∀ i : Ix 4, 3 ≤ #(B i) := λ i ↦ (mf.mp (hBmem i)).2
  have lin : ∀ i j : Ix 4, i ≠ j → (B i ∩ B j).card ≤ 1 := λ i j hij ↦
    hlin (B i) (hBL i) (B j) (hBL j) (λ h ↦ hij (injB h))
  have hn5 : 5 ≤ n := by
    have h1 := E19H2Proof.card_sdiff_pair_ge (hB3 1) (lin 1 0 (by decide))
    have h2 : (B 0 ∪ B 1).card = #(B 0) + (B 1 \ B 0).card := by
      rw [← union_sdiff_self_eq_union, unionC disjoint_sdiff]
    have h3 : (B 0 ∪ B 1).card ≤ n := by
      calc (B 0 ∪ B 1).card ≤ (Ω : Vs n).card := monoC (subset_univ _)
        _ = n := by rw [card_univ, Fintype.card_fin]
    have := hB3 0; omega
  -- Split on whether any two large blocks are disjoint
  by_cases dJ : ∃ i j : Ix 4, i ≠ j ∧ Disjoint (B i) (B j)
  · have ⟨i, j, hij, hBij⟩ := dJ
    -- Find the two remaining indices k, l
    have hkl : ∃ k l : Ix 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
      have hcard : ((Ω : Finset (Ix 4)) \ {i, j}).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
      have ⟨k, l, hkl, heq⟩ := card_eq_two.mp hcard
      have hk := md.mp (heq ▸ mem_insert_self k {l})
      have hl := md.mp (heq ▸ mem_insert_of_mem (mem_singleton_self l))
      simp only [mI, m1, not_or] at hk hl
      exact ⟨k, l, hkl, hk.2.1, hk.2.2, hl.2.1, hl.2.2⟩
    have ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := hkl
    let f : Ix 4 → Ix 4 := ![i, j, k, l]
    have hfinj : Inj f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;> first
        | rfl | exact (hij hab).elim | exact (hij hab.symm).elim
        | exact (hkl hab).elim | exact (hkl hab.symm).elim
        | exact (hki hab).elim | exact (hki hab.symm).elim
        | exact (hkj hab).elim | exact (hkj hab.symm).elim
        | exact (hli hab).elim | exact (hli hab.symm).elim
        | exact (hlj hab).elim | exact (hlj hab.symm).elim
    let e : Ix 4 ≃ Ix 4 := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    let B' : B4 n := B ∘ e
    have hB'inj : Inj B' := injB.comp e.injective
    have hB'img : Ω.image B' = ℋ := by
      rw [← hHimg]; ext X; simp only [mi, iu, true_and, B', Function.comp_apply]
      exact ⟨λ ⟨a, ha⟩ ↦ ⟨e a, ha⟩, λ ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩⟩
    have he_app : ∀ a, e a = f a := λ a ↦ Equiv.ofBijective_apply _ _ a
    have hB'01 : Disjoint (B' 0) (B' 1) := by
      dsimp only [B', Function.comp_apply]; rw [he_app 0, he_app 1]; exact hBij
    have ⟨F, hFcov⟩ := E19H2Proof.solve_disjoint_m3 B' hB'inj
      (λ a ↦ hB3 (e a)) (λ a b hab ↦ lin (e a) (e b) (λ h ↦ hab (e.injective h)))
      hB'01
    let S : Ix 3 → Vs n := ![B' 0 ∪ B' 1, B' 2, B' 3]
    let idxOf (A : Vs n) : Ix 4 :=
      if h : A ∈ ℋ then (mi.mp (hB'img.symm ▸ h)).choose else 0
    have hidx_spec : ∀ A ∈ ℋ, B' (idxOf A) = A := λ A hA ↦ by
      dsimp only [idxOf]; rw [dif_pos hA]
      exact (mi.mp (hB'img.symm ▸ hA)).choose_spec.2
    let col3 : Ix 4 → Ix 3 := ![0, 0, 1, 2]
    let colL : Vs n → Ix 3 := λ A ↦ col3 (idxOf A)
    have hcolL : ∀ A ∈ ℋ, ∀ C ∈ ℋ, A ≠ C → (A ∩ C).Nonempty → colL A ≠ colL C := by
      intro A hAmem C hCmem hne hne_inter hceq
      have hidx_ne : idxOf A ≠ idxOf C := λ h ↦ hne (by rw [← hidx_spec A hAmem, ← hidx_spec C hCmem, h])
      dsimp only [colL] at hceq
      have hA := hidx_spec A hAmem; have hC := hidx_spec C hCmem
      generalize hi : idxOf A = ia at hidx_ne hceq hA
      generalize hj' : idxOf C = jc at hidx_ne hceq hC
      fin_cases ia <;> fin_cases jc <;> simp [col3] at hceq <;> try exact (hidx_ne rfl).elim
      · have ⟨v, hv⟩ := hne_inter
        rw [← hA, ← hC] at hv
        exact dL.mp hB'01 (mb.mp hv).1 (mb.mp hv).2
      · have ⟨v, hv⟩ := hne_inter
        rw [← hA, ← hC] at hv
        exact dR.mp hB'01 (mb.mp hv).1 (mb.mp hv).2
    have hS : ∀ A ∈ ℋ, A ⊆ S (colL A) := by
      intro A hA; dsimp only [colL]
      have hAeq := hidx_spec A hA
      generalize idxOf A = ia at hAeq ⊢
      rw [← hAeq]
      fin_cases ia <;> simp [col3, S, subset_union_left, subset_union_right]
    let F' : E19H2Proof.MatchFamily ℋ S := {
      M := F.M
      card_two := F.card_two
      not_sub := λ c e' he X hX ↦ F.not_sub c e' he X (hB'img ▸ hX)
      avoids := F.avoids
      is_match := F.is_match
      edge_disj := F.edge_disj
    }
    exact E19H2Proof.color_of_matchFamily (by omega : 3 ≤ n) L hsize hlin colL hcolL S hS F'
      (λ v ↦ by
        have h := hFcov v
        have hsum : (∑ X ∈ (Ω.image B').filter (λ X ↦ v ∈ X), (#X - 1)) =
            ∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1) := by rw [hB'img]
        rw [hsum] at h; exact h)
  · -- All 4 large blocks pairwise intersect: K_4!
    push Not at dJ
    have hK4 : ∀ i j : Ix 4, i ≠ j → (B i ∩ B j).Nonempty := λ i j hij ↦
      not_disjoint_iff_nonempty_inter.mp (dJ i j hij)
    have ⟨F, hFcov⟩ := E19H2Proof.solve_K4 B injB hB3 lin hK4
    let idxOf (A : Vs n) : Ix 4 :=
      if h : A ∈ ℋ then (mi.mp (hHimg.symm ▸ h)).choose else 0
    have hidx_spec : ∀ A ∈ ℋ, B (idxOf A) = A := λ A hA ↦ by
      dsimp only [idxOf]; rw [dif_pos hA]
      exact (mi.mp (hHimg.symm ▸ hA)).choose_spec.2
    have hcolL : ∀ A ∈ ℋ, ∀ C ∈ ℋ, A ≠ C → (A ∩ C).Nonempty → idxOf A ≠ idxOf C := by
      intro A hAmem C hCmem hne _ heq
      exact hne (by rw [← hidx_spec A hAmem, ← hidx_spec C hCmem, heq])
    have hS : ∀ A ∈ ℋ, A ⊆ B (idxOf A) := λ A hA ↦ by rw [hidx_spec A hA]
    let F' : E19H2Proof.MatchFamily ℋ B := {
      M := F.M
      card_two := F.card_two
      not_sub := λ c e' he X hX ↦ F.not_sub c e' he X (hHimg ▸ hX)
      avoids := F.avoids
      is_match := F.is_match
      edge_disj := F.edge_disj
    }
    exact E19H2Proof.color_of_matchFamily (by omega : 4 ≤ n) L hsize hlin idxOf hcolL B hS F'
      (λ v ↦ by
        have h := hFcov v
        have hsum : (∑ X ∈ (Ω.image B).filter (λ X ↦ v ∈ X), (#X - 1)) =
            ∑ X ∈ ℋ.filter (λ X ↦ v ∈ X), (#X - 1) := by rw [hHimg]
        rw [hsum] at h; exact h)
