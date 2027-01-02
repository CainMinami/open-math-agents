import OMAStatements.S_mo_87328_c2
import Mathlib

/-!
Proof of mo-87328-c2. Source of the statement: https://mathoverflow.net/questions/87328 (the identity is derived
there from the bialgebra law; the page has no answer). The argument below is our own arrangement of classical
ingredients:

1. A Littlewood-Richardson tableau is the same thing as a chain of horizontal strips satisfying the ballot
   inequalities.
2. On the free abelian group on partitions let U k (D k) add (remove) a horizontal strip of size k. Reflections
   of Bender-Knuth type give that the U k commute, that the D k commute, and
   D k U m = sum over j of U (m - j) D (k - j).
3. A sign-reversing involution (partial Bender-Knuth reflection at the first failure of the ballot condition, in
   the spirit of Stembridge's proof of the Littlewood-Richardson rule) shows that the operator with matrix
   c^nu_{lam,mu} (mu fixed) is a polynomial in the U k.
4. Hence the c^nu_{lam,mu} are structure constants of a commutative associative product on partitions, the D k
   satisfy the Leibniz rule for it, and pairing both sides with the empty partition gives the identity of the
   cardinalities of the two finite sets, which is the existence of a bijection.
-/
open Finset YoungDiagram

namespace LRB

theorem rl_ext {p q : YoungDiagram} (h : ∀ i, p.rowLen i = q.rowLen i) : p = q := by
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, h]

theorem rl_le {p q : YoungDiagram} : p ≤ q ↔ ∀ i, p.rowLen i ≤ q.rowLen i := by
  constructor
  · intro h i
    by_contra hc
    push Not at hc
    have h1 : (i, q.rowLen i) ∈ p := mem_iff_lt_rowLen.2 hc
    have h2 : (i, q.rowLen i) ∈ q := h h1
    exact lt_irrefl _ (mem_iff_lt_rowLen.1 h2)
  · rintro h ⟨i, j⟩ hc
    have := mem_iff_lt_rowLen.1 hc
    exact mem_iff_lt_rowLen.2 (lt_of_lt_of_le this (h i))

/-- Young diagram with prescribed row lengths. -/
def mkYD (f : ℕ → ℕ) (hf : Antitone f) (N : ℕ) : YoungDiagram where
  cells := ((range N) ×ˢ (range (f 0))).filter (fun c => c.2 < f c.1)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hc
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hle
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hc ⊢
    have := hf h1
    omega

theorem rowLen_mkYD (f : ℕ → ℕ) (hf : Antitone f) (N : ℕ) (hN : f N = 0) (i : ℕ) :
    (mkYD f hf N).rowLen i = f i := by
  have key : ∀ j, j < (mkYD f hf N).rowLen i ↔ j < f i := by
    intro j
    rw [← mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
    simp only [mkYD, mem_filter, mem_product, mem_range]
    have h0 := hf (Nat.zero_le i)
    constructor
    · intro h; exact h.2
    · intro h
      have : i < N := by
        by_contra hc
        have := hf (not_lt.1 hc)
        omega
      omega
  have h1 := key (f i)
  have h2 := key ((mkYD f hf N).rowLen i)
  omega

open Classical in
/-- Young diagram with prescribed row lengths, total version. -/
noncomputable def toYD (f : ℕ → ℕ) : YoungDiagram :=
  if h : Antitone f ∧ ∃ N, f N = 0 then mkYD f h.1 h.2.choose else ⊥

theorem rowLen_toYD (f : ℕ → ℕ) (hf : ∀ i, f (i + 1) ≤ f i) (N : ℕ) (hN : f N = 0) (i : ℕ) :
    (toYD f).rowLen i = f i := by
  have h : Antitone f ∧ ∃ N, f N = 0 := ⟨antitone_nat_of_succ_le hf, N, hN⟩
  rw [toYD, dif_pos h]
  exact rowLen_mkYD f h.1 _ h.2.choose_spec i

theorem rl_anti (p : YoungDiagram) (i : ℕ) : p.rowLen (i + 1) ≤ p.rowLen i :=
  p.rowLen_anti _ _ (Nat.le_succ i)

theorem rl_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  by_contra h
  have : (i, 0) ∈ (⊥ : YoungDiagram) := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  exact YoungDiagram.notMem_bot _ this

theorem rl_zero (p : YoungDiagram) : ∃ N, ∀ M, N ≤ M → p.rowLen M = 0 := by
  refine ⟨p.colLen 0, fun M hM => ?_⟩
  by_contra h
  have h1 : (M, 0) ∈ p := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
  have := mem_iff_lt_colLen.1 h1
  omega

/-- Partial sums of row lengths. -/
def ps (p : YoungDiagram) (i : ℕ) : ℕ := ∑ j ∈ range i, p.rowLen j

@[simp] theorem ps_zero (p : YoungDiagram) : ps p 0 = 0 := by simp [ps]
theorem ps_succ (p : YoungDiagram) (i : ℕ) : ps p (i + 1) = ps p i + p.rowLen i := by
  exact sum_range_succ _ _

theorem ps_eq (p : YoungDiagram) (i : ℕ) : ps p i = #{c ∈ p.cells | c.1 < i} := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range i)]
  · apply sum_congr rfl
    intro j hj
    rw [rowLen_eq_card]
    apply congrArg Finset.card
    ext ⟨a, b⟩
    simp only [YoungDiagram.row, mem_filter, mem_range] at hj ⊢
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by have : a = j := h2; show a < i; omega⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro c hc
    simpa using (mem_filter.1 hc).2

theorem card_eq_ps (p : YoungDiagram) (N : ℕ) (hN : ∀ M, N ≤ M → p.rowLen M = 0) :
    p.card = ps p N := by
  rw [ps_eq]
  apply congrArg Finset.card (a₁ := p.cells)
  ext ⟨a, b⟩
  simp only [mem_filter, iff_self_and]
  intro h
  rw [YoungDiagram.mem_cells, mem_iff_lt_rowLen] at h
  by_contra hc
  have := hN a (by simpa using hc)
  omega

/-- `q / p` is a horizontal strip. -/
def strip (p q : YoungDiagram) : Prop := ∀ i, p.rowLen i ≤ q.rowLen i ∧ q.rowLen (i + 1) ≤ p.rowLen i

/-- `q / p` is a horizontal strip of size `k`. -/
def hs (k : ℕ) (p q : YoungDiagram) : Prop := strip p q ∧ q.card = p.card + k

theorem finite_card_le (n : ℕ) : {p : YoungDiagram | p.card ≤ n}.Finite := by
  have hinj : Function.Injective (fun p : YoungDiagram => p.cells) := by
    intro p q h
    exact YoungDiagram.ext h
  apply Set.Finite.of_finite_image (f := fun p : YoungDiagram => p.cells) _ hinj.injOn
  apply (Finset.finite_toSet ((range n ×ˢ range n).powerset)).subset
  rintro _ ⟨p, hp, rfl⟩
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
  rintro ⟨i, j⟩ hc
  have hc' : (i, j) ∈ p := hc
  simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
  have hp' : p.card ≤ n := hp
  have h1 : #(range (i + 1)) ≤ #p.cells := by
    apply card_le_card_of_injOn (fun k => (k, j))
    · intro k hk
      have : k < i + 1 := by simpa using hk
      exact p.up_left_mem (by omega) le_rfl hc'
    · intro a _ b _ h; simpa using h
  have h2 : #(range (j + 1)) ≤ #p.cells := by
    apply card_le_card_of_injOn (fun k => (i, k))
    · intro k hk
      have : k < j + 1 := by simpa using hk
      exact p.up_left_mem le_rfl (by omega) hc'
    · intro a _ b _ h; simpa using h
  rw [card_range] at h1 h2
  change _ ≤ p.card at h1
  change _ ≤ p.card at h2
  omega

/-- All Young diagrams with at most `n` cells. -/
noncomputable def BB (n : ℕ) : Finset YoungDiagram := (finite_card_le n).toFinset

theorem mem_BB {n : ℕ} {p : YoungDiagram} : p ∈ BB n ↔ p.card ≤ n := by
  simp [BB]

/-- Bender-Knuth reflection of the middle of three partitions. -/
def bkf (a b c : YoungDiagram) : ℕ → ℕ
  | 0 => max (a.rowLen 0) (c.rowLen 1) + c.rowLen 0 - b.rowLen 0
  | (i + 1) => max (a.rowLen (i + 1)) (c.rowLen (i + 2)) + min (c.rowLen (i + 1)) (a.rowLen i) - b.rowLen (i + 1)

theorem bk_spec {a b c : YoungDiagram} (h1 : strip a b) (h2 : strip b c) :
    strip a (toYD (bkf a b c)) ∧ strip (toYD (bkf a b c)) c ∧
      b.card + (toYD (bkf a b c)).card = a.card + c.card ∧
      toYD (bkf a (toYD (bkf a b c)) c) = b := by
  obtain ⟨N, hN⟩ := rl_zero c
  have hr : ∀ i, (toYD (bkf a b c)).rowLen i = bkf a b c i := by
    apply rowLen_toYD _ _ (N + 1)
    · have := hN (N + 1) (by omega)
      have := hN (N + 2) (by omega)
      have := h1 (N + 1); have := h2 (N + 1)
      simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    · intro i
      rcases i with _ | i
      · have := h1 0; have := h2 0; have := h1 1; have := h2 1
        simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
      · have := h1 (i + 1); have := h2 (i + 1); have := h1 (i + 2); have := h2 (i + 2)
        have := h1 i; have := h2 i
        simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  have s1 : strip a (toYD (bkf a b c)) := by
    intro i
    rw [hr, hr]
    have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
    rcases i with _ | i
    · simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    · have := h1 i; have := h2 i
      simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  have s2 : strip (toYD (bkf a b c)) c := by
    intro i
    rw [hr]
    have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
    rcases i with _ | i
    · simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    · have := h1 i; have := h2 i
      simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  refine ⟨s1, s2, ?_, ?_⟩
  · have key : ∀ J, ps b (J + 1) + ps (toYD (bkf a b c)) (J + 1) =
        ps c (J + 1) + ps a J + max (a.rowLen J) (c.rowLen (J + 1)) := by
      intro J
      induction J with
      | zero =>
        have := h1 0; have := h2 0
        simp only [ps_succ, ps_zero, hr, bkf]; simp only [zero_add, add_assoc, Nat.reduceAdd] at *; omega
      | succ J ih =>
        have := h1 J; have := h2 J; have := h1 (J + 1); have := h2 (J + 1)
        rw [ps_succ b (J + 1), ps_succ (toYD _) (J + 1), ps_succ c (J + 1), ps_succ a J, hr]
        simp only [bkf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    have hb : ∀ M, N ≤ M → b.rowLen M = 0 := fun M hM => by
      have := hN M hM; have := h2 M; omega
    have ha : ∀ M, N ≤ M → a.rowLen M = 0 := fun M hM => by
      have := hb M hM; have := h1 M; omega
    have hb' : ∀ M, N ≤ M → (toYD (bkf a b c)).rowLen M = 0 := fun M hM => by
      have := hN M hM; have := s2 M; omega
    have := key N
    rw [ps_succ, ps_succ, ps_succ, hN N le_rfl, hb N le_rfl, hb' N le_rfl, ha N le_rfl,
      hN (N + 1) (by omega)] at this
    rw [card_eq_ps b N hb, card_eq_ps a N ha, card_eq_ps c N hN, card_eq_ps _ N hb']
    omega
  · have e : bkf a (toYD (bkf a b c)) c = b.rowLen := by
      funext i
      have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
      rcases i with _ | i
      · simp only [bkf, hr]; simp only [zero_add, add_assoc, Nat.reduceAdd] at *; omega
      · have := h1 i; have := h2 i
        simp only [bkf, hr]; simp only [zero_add, add_assoc, Nat.reduceAdd] at *; omega
    apply rl_ext
    intro i
    rw [e]
    obtain ⟨N', hN'⟩ := rl_zero b
    exact rowLen_toYD _ (rl_anti b) N' (hN' _ le_rfl) i

/-- From a common upper partition to a common lower one. -/
def dnf (l n t : YoungDiagram) : ℕ → ℕ := fun i =>
  max (l.rowLen (i + 1)) (n.rowLen (i + 1)) + min (l.rowLen i) (n.rowLen i) - t.rowLen (i + 1)

/-- From a common lower partition to a common upper one. -/
def upf (l n t : YoungDiagram) (j : ℕ) : ℕ → ℕ
  | 0 => max (l.rowLen 0) (n.rowLen 0) + j
  | (i + 1) => max (l.rowLen (i + 1)) (n.rowLen (i + 1)) + min (l.rowLen i) (n.rowLen i) - t.rowLen i

theorem toYD_rowLen (b : YoungDiagram) : toYD b.rowLen = b := by
  apply rl_ext
  intro i
  obtain ⟨N', hN'⟩ := rl_zero b
  exact rowLen_toYD _ (rl_anti b) N' (hN' _ le_rfl) i

theorem size_aux {l n t t' : YoungDiagram} {j : ℕ} (h0 : t.rowLen 0 = max (l.rowLen 0) (n.rowLen 0) + j)
    (h : ∀ i, t.rowLen (i + 1) + t'.rowLen i =
      max (l.rowLen (i + 1)) (n.rowLen (i + 1)) + min (l.rowLen i) (n.rowLen i)) :
    t.card + t'.card = l.card + n.card + j := by
  obtain ⟨N1, hN1⟩ := rl_zero l
  obtain ⟨N2, hN2⟩ := rl_zero n
  obtain ⟨N3, hN3⟩ := rl_zero t
  obtain ⟨N4, hN4⟩ := rl_zero t'
  have key : ∀ J, ps t (J + 1) + ps t' J = j + ps l J + ps n J + max (l.rowLen J) (n.rowLen J) := by
    intro J
    induction J with
    | zero => simp only [ps_succ, ps_zero]; omega
    | succ J ih =>
      rw [ps_succ t (J + 1), ps_succ t' J, ps_succ l J, ps_succ n J]
      have := h J
      omega
  have hk := key (N1 + N2 + N3 + N4)
  rw [hN1 _ (by omega), hN2 _ (by omega)] at hk
  rw [card_eq_ps l (N1 + N2 + N3 + N4) (fun M hM => hN1 M (by omega)),
    card_eq_ps n (N1 + N2 + N3 + N4) (fun M hM => hN2 M (by omega)),
    card_eq_ps t (N1 + N2 + N3 + N4 + 1) (fun M hM => hN3 M (by omega)),
    card_eq_ps t' (N1 + N2 + N3 + N4) (fun M hM => hN4 M (by omega))]
  omega

theorem dn_spec {l n t : YoungDiagram} (h1 : strip l t) (h2 : strip n t) :
    strip (toYD (dnf l n t)) l ∧ strip (toYD (dnf l n t)) n ∧
    t.card + (toYD (dnf l n t)).card = l.card + n.card + (t.rowLen 0 - max (l.rowLen 0) (n.rowLen 0)) ∧
    toYD (upf l n (toYD (dnf l n t)) (t.rowLen 0 - max (l.rowLen 0) (n.rowLen 0))) = t := by
  obtain ⟨N, hN⟩ := rl_zero t
  have hr : ∀ i, (toYD (dnf l n t)).rowLen i = dnf l n t i := by
    apply rowLen_toYD _ _ N
    · have := hN N (by omega)
      have := hN (N + 1) (by omega)
      have := h1 N; have := h2 N; have := h1 (N + 1); have := h2 (N + 1)
      simp only [dnf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    · intro i
      have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
      have := h1 (i + 2); have := h2 (i + 2)
      simp only [dnf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  have h0 := h1 0
  have h0' := h2 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [hr]
    have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
    simp only [dnf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  · intro i
    rw [hr]
    have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
    simp only [dnf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  · apply size_aux
    · omega
    · intro i
      rw [hr]
      have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
      simp only [dnf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  · have e : upf l n (toYD (dnf l n t)) (t.rowLen 0 - max (l.rowLen 0) (n.rowLen 0)) = t.rowLen := by
      funext i
      rcases i with _ | i
      · simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
      · have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
        simp only [upf, hr, dnf]; simp only [zero_add, add_assoc, Nat.reduceAdd] at *; omega
    rw [e, toYD_rowLen]

theorem up_spec {l n t : YoungDiagram} (j : ℕ) (h1 : strip t l) (h2 : strip t n) :
    strip l (toYD (upf l n t j)) ∧ strip n (toYD (upf l n t j)) ∧
    (toYD (upf l n t j)).card + t.card = l.card + n.card + j ∧
    (toYD (upf l n t j)).rowLen 0 - max (l.rowLen 0) (n.rowLen 0) = j ∧
    toYD (dnf l n (toYD (upf l n t j))) = t := by
  obtain ⟨N, hN⟩ := rl_zero l
  obtain ⟨N', hN'⟩ := rl_zero n
  have hr : ∀ i, (toYD (upf l n t j)).rowLen i = upf l n t j i := by
    apply rowLen_toYD _ _ (N + N' + 1)
    · have := hN (N + N') (by omega)
      have := hN (N + N' + 1) (by omega)
      have := hN' (N + N') (by omega)
      have := hN' (N + N' + 1) (by omega)
      simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    · intro i
      have := h1 i; have := h2 i; have := h1 (i + 1); have := h2 (i + 1)
      rcases i with _ | i
      · simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
      · have := h1 i; have := h2 i
        simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hr, hr]
    have := h1 i; have := h2 i
    rcases i with _ | i
    · simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    · have := h1 i; have := h2 i
      simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  · intro i
    rw [hr, hr]
    have := h1 i; have := h2 i
    rcases i with _ | i
    · simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
    · have := h1 i; have := h2 i
      simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  · apply size_aux
    · rw [hr]; simp only [upf]
    · intro i
      rw [hr]
      have := h1 i; have := h2 i
      simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  · rw [hr]; simp only [upf, zero_add, add_assoc, Nat.reduceAdd] at *; omega
  · have e : dnf l n (toYD (upf l n t j)) = t.rowLen := by
      funext i
      have := h1 i; have := h2 i
      simp only [hr, dnf, upf]; omega
    rw [e, toYD_rowLen]

/-- The ballot condition fails at row `i`, in terms of partial sums. -/
def Bad (a b c : YoungDiagram) (i : ℕ) : Prop := ps b (i + 1) + ps b i < ps c (i + 1) + ps a i

/-- Partial Bender-Knuth reflection. -/
def pbk (a b c : YoungDiagram) (i₀ : ℕ) : ℕ → ℕ := fun j =>
  if j < i₀ then b.rowLen j else
  if j = i₀ then max (a.rowLen j) (c.rowLen (j + 1)) +
    (ps c (i₀ + 1) + ps a i₀ - ps b (i₀ + 1) - ps b i₀ - 1) else
  max (a.rowLen j) (c.rowLen (j + 1)) + min (c.rowLen j) (a.rowLen (j - 1)) - b.rowLen j

theorem pbk_spec {a b c : YoungDiagram} {i₀ : ℕ} (h1 : strip a b) (h2 : strip b c)
    (hb : Bad a b c i₀) (hn : ∀ i < i₀, ¬ Bad a b c i) :
    strip a (toYD (pbk a b c i₀)) ∧ strip (toYD (pbk a b c i₀)) c ∧
      b.card + (toYD (pbk a b c i₀)).card + 1 = a.card + c.card ∧
      Bad a (toYD (pbk a b c i₀)) c i₀ ∧
      (∀ i ≤ i₀, ps (toYD (pbk a b c i₀)) i = ps b i) ∧
      toYD (pbk a (toYD (pbk a b c i₀)) c i₀) = b := by
  have bd : ∀ j, a.rowLen j ≤ pbk a b c i₀ j ∧ c.rowLen (j + 1) ≤ pbk a b c i₀ j ∧
      pbk a b c i₀ j ≤ c.rowLen j ∧ (∀ j', j = j' + 1 → pbk a b c i₀ j ≤ a.rowLen j') := by
    intro j
    have e1 := h1 j; have e2 := h2 j
    have e3 := ps_succ b i₀; have e4 := ps_succ c i₀
    unfold Bad at hb
    rcases j with _ | j
    · simp only [pbk]
      split_ifs with c1 c2
      · refine ⟨by omega, by omega, by omega, by intro j' hj'; first | omega | exact hj'.elim⟩
      · subst c2
        simp only [ps_zero] at *
        refine ⟨by omega, by omega, by omega, by intro j' hj'; first | omega | exact hj'.elim⟩
      · omega
    · have e5 := h1 j; have e6 := h2 j
      simp only [pbk]
      split_ifs with c1 c2
      · refine ⟨by omega, by omega, by omega, ?_⟩
        intro j' hj'
        obtain rfl : j = j' := by omega
        omega
      · subst c2
        have e7 := hn j (by omega)
        unfold Bad at e7
        have e8 := ps_succ b j; have e9 := ps_succ c j; have e10 := ps_succ a j
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro j' hj'
        obtain rfl : j = j' := by omega
        omega
      · simp only [Nat.add_sub_cancel]
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro j' hj'
        obtain rfl : j = j' := by omega
        omega
  obtain ⟨N, hN⟩ := rl_zero c
  have hr : ∀ i, (toYD (pbk a b c i₀)).rowLen i = pbk a b c i₀ i := by
    apply rowLen_toYD _ _ N
    · have := (bd N).2.2.1; have := hN N le_rfl; omega
    · intro i
      have := (bd (i + 1)).2.2.2 i rfl; have := (bd i).1; omega
  have s1 : strip a (toYD (pbk a b c i₀)) := fun i => by
    rw [hr, hr]; exact ⟨(bd i).1, (bd (i + 1)).2.2.2 i rfl⟩
  have s2 : strip (toYD (pbk a b c i₀)) c := fun i => by
    rw [hr]; exact ⟨(bd i).2.2.1, (bd i).2.1⟩
  have hp : ∀ i ≤ i₀, ps (toYD (pbk a b c i₀)) i = ps b i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [ps_succ, ps_succ, ih (by omega), hr]
      simp only [pbk]
      rw [if_pos (by omega)]
  have hi0 : pbk a b c i₀ i₀ = max (a.rowLen i₀) (c.rowLen (i₀ + 1)) +
    (ps c (i₀ + 1) + ps a i₀ - ps b (i₀ + 1) - ps b i₀ - 1) := by simp [pbk]
  have hgt : ∀ j, i₀ ≤ j → pbk a b c i₀ (j + 1) =
      max (a.rowLen (j + 1)) (c.rowLen (j + 2)) + min (c.rowLen (j + 1)) (a.rowLen j) - b.rowLen (j + 1) := by
    intro j hj
    simp only [pbk]
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  have e0 := hp i₀ le_rfl
  have e1 := ps_succ (toYD (pbk a b c i₀)) i₀
  rw [hr, hi0] at e1
  have hb2 : Bad a (toYD (pbk a b c i₀)) c i₀ := by
    unfold Bad at hb ⊢
    have := h1 i₀; have := h2 i₀
    have := ps_succ b i₀
    omega
  refine ⟨s1, s2, ?_, hb2, hp, ?_⟩
  · have key : ∀ J, i₀ ≤ J → ps b (J + 1) + ps (toYD (pbk a b c i₀)) (J + 1) + 1 =
        ps c (J + 1) + ps a J + max (a.rowLen J) (c.rowLen (J + 1)) := by
      intro J hJ
      induction J, hJ using Nat.le_induction with
      | base => unfold Bad at hb; omega
      | succ J hJ ih =>
        have := h1 J; have := h2 J; have := h1 (J + 1); have := h2 (J + 1)
        rw [ps_succ b (J + 1), ps_succ (toYD _) (J + 1), ps_succ c (J + 1), ps_succ a J, hr, hgt J hJ]
        simp only [add_assoc, Nat.reduceAdd] at *
        omega
    have hb0 : ∀ M, N ≤ M → b.rowLen M = 0 := fun M hM => by
      have := hN M hM; have := h2 M; omega
    have ha : ∀ M, N ≤ M → a.rowLen M = 0 := fun M hM => by
      have := hb0 M hM; have := h1 M; omega
    have hb' : ∀ M, N ≤ M → (toYD (pbk a b c i₀)).rowLen M = 0 := fun M hM => by
      have := hN M hM; have := s2 M; omega
    have := key (N + i₀) (by omega)
    rw [hN (N + i₀ + 1) (by omega), ha (N + i₀) (by omega)] at this
    rw [card_eq_ps b (N + i₀ + 1) (fun M hM => hb0 M (by omega)),
      card_eq_ps a (N + i₀) (fun M hM => ha M (by omega)),
      card_eq_ps c (N + i₀ + 1) (fun M hM => hN M (by omega)),
      card_eq_ps _ (N + i₀ + 1) (fun M hM => hb' M (by omega))]
    omega
  · have e : pbk a (toYD (pbk a b c i₀)) c i₀ = b.rowLen := by
      funext j
      rcases lt_trichotomy j i₀ with hj | hj | hj
      · have : pbk a (toYD (pbk a b c i₀)) c i₀ j = (toYD (pbk a b c i₀)).rowLen j := by
          simp only [pbk]; rw [if_pos hj]
        rw [this, hr]; simp only [pbk]; rw [if_pos hj]
      · subst hj
        have : pbk a (toYD (pbk a b c j)) c j j = max (a.rowLen j) (c.rowLen (j + 1)) +
          (ps c (j + 1) + ps a j - ps (toYD (pbk a b c j)) (j + 1) - ps (toYD (pbk a b c j)) j - 1) := by
          simp [pbk]
        rw [this]
        unfold Bad at hb
        have := h1 j; have := h2 j; have := ps_succ b j
        omega
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have : pbk a (toYD (pbk a b c i₀)) c i₀ (j + 1) =
            max (a.rowLen (j + 1)) (c.rowLen (j + 2)) + min (c.rowLen (j + 1)) (a.rowLen j)
              - (toYD (pbk a b c i₀)).rowLen (j + 1) := by
          simp only [pbk]
          rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
        rw [this, hr, hgt j (by omega)]
        have := h1 j; have := h2 j; have := h1 (j + 1); have := h2 (j + 1)
        omega
    rw [e, toYD_rowLen]

end LRB

namespace LRB

/-- Chains of horizontal strips of length `n` from `lam` to `nu`. -/
def IsCh (n : ℕ) (lam nu : YoungDiagram) (p : ℕ → YoungDiagram) : Prop :=
  p 0 = lam ∧ (∀ j, n ≤ j → p j = nu) ∧ ∀ j, strip (p j) (p (j + 1))

theorem strip_refl (p : YoungDiagram) : strip p p := fun i => ⟨le_rfl, rl_anti p i⟩
theorem strip_le {p q : YoungDiagram} (h : strip p q) : p ≤ q := rl_le.2 fun i => (h i).1

theorem card_mono {p q : YoungDiagram} (h : p ≤ q) : p.card ≤ q.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.2 h)

theorem ps_mono {p q : YoungDiagram} (h : p ≤ q) (i : ℕ) : ps p i ≤ ps q i :=
  sum_le_sum fun j _ => rl_le.1 h j

theorem IsCh.mono {n : ℕ} {lam nu : YoungDiagram} {p : ℕ → YoungDiagram} (h : IsCh n lam nu p) :
    Monotone p := monotone_nat_of_le_succ fun j => strip_le (h.2.2 j)

theorem IsCh.le_nu {n : ℕ} {lam nu : YoungDiagram} {p : ℕ → YoungDiagram} (h : IsCh n lam nu p)
    (j : ℕ) : p j ≤ nu :=
  (h.mono (le_max_left j n)).trans (h.2.1 _ (le_max_right j n)).le

theorem finite_ch (n : ℕ) (lam nu : YoungDiagram) : {p | IsCh n lam nu p}.Finite := by
  apply Set.Finite.of_finite_image (f := fun (p : ℕ → YoungDiagram) (j : Fin n) => p j)
  · apply (Fintype.piFinset (fun _ : Fin n => BB nu.card)).finite_toSet.subset
    rintro _ ⟨p, hp, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    exact mem_BB.2 (card_mono (IsCh.le_nu hp j))
  · intro p hp q hq h
    funext j
    by_cases hj : j < n
    · exact congrFun h ⟨j, hj⟩
    · rw [hp.2.1 j (by omega), hq.2.1 j (by omega)]

/-- The finite set of chains. -/
noncomputable def Ch (n : ℕ) (lam nu : YoungDiagram) : Finset (ℕ → YoungDiagram) :=
  (finite_ch n lam nu).toFinset

theorem mem_Ch {n : ℕ} {lam nu : YoungDiagram} {p : ℕ → YoungDiagram} :
    p ∈ Ch n lam nu ↔ IsCh n lam nu p := by
  simp [Ch]

/-- Failure of the ballot condition for the letters `k`, `k+1` at row `i`. -/
def Badp (p : ℕ → YoungDiagram) (k i : ℕ) : Prop := Bad (p k) (p (k + 1)) (p (k + 2)) i

/-- The failure that is repaired. -/
def Sel (p : ℕ → YoungDiagram) (k i : ℕ) : Prop :=
  Badp p k i ∧ (∀ k' i', i' < i → ¬ Badp p k' i') ∧ ∀ k', k < k' → ¬ Badp p k' i

theorem bad_lt {n : ℕ} {lam nu : YoungDiagram} {p : ℕ → YoungDiagram} (h : IsCh n lam nu p)
    {k i : ℕ} (hb : Badp p k i) : k + 2 ≤ n := by
  by_contra hc
  unfold Badp Bad at hb
  rw [h.2.1 (k + 1) (by omega), h.2.1 (k + 2) (by omega)] at hb
  have := ps_mono (h.le_nu k) i
  omega

open Classical in
theorem exists_sel {n : ℕ} {lam nu : YoungDiagram} {p : ℕ → YoungDiagram} (h : IsCh n lam nu p)
    (hb : ∃ k i, Badp p k i) : ∃ k i, Sel p k i := by
  have hb' : ∃ i, ∃ k, Badp p k i := by
    obtain ⟨k, i, h⟩ := hb; exact ⟨i, k, h⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hb'
  refine ⟨Nat.findGreatest (fun k => Badp p k (Nat.find hb')) n, Nat.find hb', ?_, ?_, ?_⟩
  · have := bad_lt h hk
    exact Nat.findGreatest_spec (P := fun k => Badp p k (Nat.find hb')) (by omega : k ≤ n) hk
  · intro k' i' hi' hc
    exact Nat.find_min hb' hi' ⟨k', hc⟩
  · intro k' hk' hc
    have := bad_lt h hc
    exact Nat.findGreatest_is_greatest hk' (by omega) hc

theorem sel_unique {p : ℕ → YoungDiagram} {k i k' i' : ℕ} (h : Sel p k i) (h' : Sel p k' i') :
    k = k' ∧ i = i' := by
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hl | hl | hl
    · exact absurd h.1 (h'.2.1 _ _ hl)
    · exact hl
    · exact absurd h'.1 (h.2.1 _ _ hl)
  subst hi
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy k k' with hl | hl | hl
  · exact absurd h'.1 (h.2.2 _ hl)
  · exact hl
  · exact absurd h.1 (h'.2.2 _ hl)

/-- The sign-reversing move. -/
noncomputable def phi (p : ℕ → YoungDiagram) (k i : ℕ) : ℕ → YoungDiagram :=
  Function.update p (k + 1) (toYD (pbk (p k) (p (k + 1)) (p (k + 2)) i))

theorem phi_self (p : ℕ → YoungDiagram) (k i : ℕ) :
    phi p k i (k + 1) = toYD (pbk (p k) (p (k + 1)) (p (k + 2)) i) := by simp [phi]

theorem phi_ne (p : ℕ → YoungDiagram) (k i j : ℕ) (h : j ≠ k + 1) : phi p k i j = p j := by
  simp [phi, h]

theorem phi_spec {n : ℕ} {lam nu : YoungDiagram} {p : ℕ → YoungDiagram} (h : IsCh n lam nu p)
    {k i : ℕ} (hs : Sel p k i) :
    IsCh n lam nu (phi p k i) ∧ Sel (phi p k i) k i ∧ phi (phi p k i) k i = p ∧
    (p (k + 1)).card + (phi p k i (k + 1)).card + 1 = (p k).card + (p (k + 2)).card := by
  have hk := bad_lt h hs.1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := pbk_spec (h.2.2 k) (h.2.2 (k + 1)) hs.1 (fun i' hi' => hs.2.1 k i' hi')
  have e0 := phi_ne p k i k (by omega)
  have e1 := phi_self p k i
  have e2 := phi_ne p k i (k + 2) (by omega)
  have hps : ∀ j i', i' ≤ i → ps (phi p k i j) i' = ps (p j) i' := by
    intro j i' hi'
    by_cases hj : j = k + 1
    · subst hj; rw [e1]; exact a5 i' hi'
    · rw [phi_ne p k i j hj]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [phi_ne _ _ _ _ (by omega)]; exact h.1
  · intro j hj
    rw [phi_ne _ _ _ _ (by omega)]; exact h.2.1 j hj
  · intro j
    by_cases h1 : j = k
    · subst h1; rw [e0, e1]; exact a1
    · by_cases h2 : j = k + 1
      · subst h2; rw [e1, e2]; exact a2
      · rw [phi_ne _ _ _ _ h2, phi_ne _ _ _ _ (by omega)]; exact h.2.2 j
  · unfold Badp; rw [e0, e1, e2]; exact a4
  · intro k' i' hi'
    have := hs.2.1 k' i' hi'
    unfold Badp Bad at this ⊢
    rw [hps _ _ (by omega), hps _ _ (by omega), hps _ _ (by omega), hps _ _ (by omega)]
    exact this
  · intro k' hk'
    have := hs.2.2 k' hk'
    unfold Badp Bad at this ⊢
    rw [hps k' i le_rfl, phi_ne p k i (k' + 1) (by omega), phi_ne p k i (k' + 2) (by omega)]
    exact this
  · funext j
    by_cases hj : j = k + 1
    · subst hj
      rw [phi_self, e0, e1, e2]; exact a6
    · rw [phi_ne _ _ _ _ hj, phi_ne _ _ _ _ hj]
  · rw [e1]; exact a3

/-- Content of a chain. -/
def cont (p : ℕ → YoungDiagram) (j : ℕ) : ℕ := (p (j + 1)).card - (p j).card

/-- The alternating weight of a content. -/
def wt (mu : YoungDiagram) (n : ℕ) (v : Fin n → ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n =>
    if v j + (n - 1 - j.val) = mu.rowLen i + (n - 1 - i.val) then (1 : ℤ) else 0).det

theorem wt_swap (mu : YoungDiagram) (n : ℕ) (v v' : Fin n → ℕ) (k : ℕ) (hk : k + 1 < n)
    (h1 : v' ⟨k, by omega⟩ + 1 = v ⟨k + 1, hk⟩) (h2 : v' ⟨k + 1, hk⟩ = v ⟨k, by omega⟩ + 1)
    (h3 : ∀ j : Fin n, j.val ≠ k → j.val ≠ k + 1 → v' j = v j) : wt mu n v' = - wt mu n v := by
  have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have := Matrix.det_permute' (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩)
    (Matrix.of fun i j : Fin n =>
      if v j + (n - 1 - j.val) = mu.rowLen i + (n - 1 - i.val) then (1 : ℤ) else 0)
  rw [Equiv.Perm.sign_swap hne] at this
  have e : wt mu n v' = -1 * wt mu n v := by
    unfold wt
    have h' := this
    push_cast at h'
    rw [← h']
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
    by_cases c1 : j = ⟨k, by omega⟩
    · subst c1
      rw [Equiv.swap_apply_left]
      have : v' ⟨k, by omega⟩ + (n - 1 - k) = v ⟨k + 1, hk⟩ + (n - 1 - (k + 1)) := by omega
      simp only [this]
    · by_cases c2 : j = ⟨k + 1, hk⟩
      · subst c2
        rw [Equiv.swap_apply_right]
        have : v' ⟨k + 1, hk⟩ + (n - 1 - (k + 1)) = v ⟨k, by omega⟩ + (n - 1 - k) := by omega
        simp only [this]
      · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]
        have : v' j = v j := by
          apply h3
          · intro h; apply c1; exact Fin.ext h
          · intro h; apply c2; exact Fin.ext h
        rw [this]
  rw [e]; ring

theorem wt_ne_zero {mu : YoungDiagram} {n : ℕ} {v : Fin n → ℕ} (h : wt mu n v ≠ 0) :
    ∃ w : Equiv.Perm (Fin n), ∀ j, v j + (n - 1 - j.val) = mu.rowLen (w j) + (n - 1 - (w j).val) := by
  unfold wt at h
  rw [Matrix.det_apply] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, fun j => ?_⟩
  by_contra hc
  apply hw
  have : ∏ i, (Matrix.of fun i j : Fin n =>
    if v j + (n - 1 - j.val) = mu.rowLen i + (n - 1 - i.val) then (1 : ℤ) else 0) (w i) i = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [Matrix.of_apply]
    rw [if_neg hc]
  rw [this, smul_zero]

open Classical in
theorem wt_antitone (mu : YoungDiagram) (n : ℕ) (v : Fin n → ℕ) (hv : ∀ i j : Fin n, i ≤ j → v j ≤ v i) :
    wt mu n v = if (∀ j : Fin n, v j = mu.rowLen j) then 1 else 0 := by
  split_ifs with h
  · unfold wt
    have : (Matrix.of fun i j : Fin n =>
      if v j + (n - 1 - j.val) = mu.rowLen i + (n - 1 - i.val) then (1 : ℤ) else 0) = 1 := by
      ext i j
      simp only [Matrix.of_apply, Matrix.one_apply]
      rw [h j]
      by_cases c : i = j
      · subst c; simp
      · rw [if_neg c, if_neg]
        intro hc
        have hi := i.isLt; have hj := j.isLt
        rcases lt_or_gt_of_ne (fun h => c (Fin.ext h) : i.val ≠ j.val) with hl | hl
        · have := mu.rowLen_anti _ _ hl.le; omega
        · have := mu.rowLen_anti _ _ hl.le; omega
    rw [this, Matrix.det_one]
  · by_contra hc
    obtain ⟨w, hw⟩ := wt_ne_zero hc
    have hmono : StrictMono w := by
      intro i j hij
      by_contra hlt
      have hle : w j ≤ w i := not_lt.1 hlt
      have e1 := hw i; have e2 := hw j
      have hvij := hv i j hij.le
      have := mu.rowLen_anti _ _ (show (w j).val ≤ (w i).val from hle)
      have hi := i.isLt; have hj := j.isLt
      have hij' : i.val < j.val := hij
      have hle' : (w j).val ≤ (w i).val := hle
      have := (w i).isLt
      omega
    have hid : (w : Fin n → Fin n) = id := by
      apply (StrictMono.range_inj hmono strictMono_id).1
      rw [w.surjective.range_eq, Function.surjective_id.range_eq]
    apply h
    intro j
    have := hw j
    rw [show w j = j from congrFun hid j] at this
    omega

theorem good_cont {n : ℕ} {lam nu : YoungDiagram} {p : ℕ → YoungDiagram} (h : IsCh n lam nu p)
    (hg : ∀ k i, ¬ Badp p k i) : Antitone (cont p) := by
  apply antitone_nat_of_succ_le
  intro k
  obtain ⟨N0, h0⟩ := rl_zero (p k)
  obtain ⟨N1, h1⟩ := rl_zero (p (k + 1))
  obtain ⟨N2, h2⟩ := rl_zero (p (k + 2))
  have := hg k (N0 + N1 + N2)
  unfold Badp Bad at this
  rw [← card_eq_ps (p k) _ (fun M hM => h0 M (by omega)), ← card_eq_ps (p (k + 1)) _ (fun M hM => h1 M (by omega)),
    ← card_eq_ps (p (k + 2)) _ (fun M hM => h2 M (by omega)),
    ← card_eq_ps (p (k + 1)) _ (fun M hM => h1 M (by omega))] at this
  have m1 := card_mono (strip_le (h.2.2 k))
  have m2 := card_mono (strip_le (h.2.2 (k + 1)))
  unfold cont
  rw [show k + 1 + 1 = k + 2 from rfl] at *
  omega

open Classical in
/-- Littlewood-Richardson chains. -/
noncomputable def LRCh (n : ℕ) (lam mu nu : YoungDiagram) : Finset (ℕ → YoungDiagram) :=
  {p ∈ Ch n lam nu | (∀ k i, ¬ Badp p k i) ∧ ∀ j : Fin n, cont p j = mu.rowLen j}

open Classical in
theorem signed_sum (n : ℕ) (lam mu nu : YoungDiagram) :
    ∑ p ∈ Ch n lam nu, wt mu n (fun j => cont p j) = #(LRCh n lam mu nu) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => ∀ k i, ¬ Badp p k i)]
  have hz : ∑ p ∈ Ch n lam nu with ¬ ∀ k i, ¬ Badp p k i, wt mu n (fun j => cont p j) = 0 := by
    have hex : ∀ p ∈ (Ch n lam nu).filter (fun p => ¬ ∀ k i, ¬ Badp p k i), ∃ k i, Sel p k i := by
      intro p hp
      rw [mem_filter, mem_Ch] at hp
      apply exists_sel hp.1
      have := hp.2
      push Not at this
      exact this
    choose! K I hKI using hex
    have hspec : ∀ p ∈ (Ch n lam nu).filter (fun p => ¬ ∀ k i, ¬ Badp p k i), _ := fun p hp =>
      phi_spec (mem_Ch.1 (mem_filter.1 hp).1) (hKI p hp)
    have hmem : ∀ p ∈ (Ch n lam nu).filter (fun p => ¬ ∀ k i, ¬ Badp p k i),
        phi p (K p) (I p) ∈ (Ch n lam nu).filter (fun p => ¬ ∀ k i, ¬ Badp p k i) := by
      intro p hp
      rw [mem_filter, mem_Ch]
      exact ⟨(hspec p hp).1, fun h => h _ _ (hspec p hp).2.1.1⟩
    have hsum : ∀ p ∈ (Ch n lam nu).filter (fun p => ¬ ∀ k i, ¬ Badp p k i),
        wt mu n (fun j => cont p j) + wt mu n (fun j => cont (phi p (K p) (I p)) j) = 0 := by
      intro p hp
      have hc := mem_Ch.1 (mem_filter.1 hp).1
      obtain ⟨c1, c2, c3, c4⟩ := hspec p hp
      have hk := bad_lt hc (hKI p hp).1
      have m1 := card_mono (strip_le (hc.2.2 (K p)))
      have m2 := card_mono (strip_le (hc.2.2 (K p + 1)))
      have m3 := card_mono (strip_le (c1.2.2 (K p)))
      have m4 := card_mono (strip_le (c1.2.2 (K p + 1)))
      have e0 := phi_ne p (K p) (I p) (K p) (by omega)
      have e2 := phi_ne p (K p) (I p) (K p + 2) (by omega)
      rw [e0] at m3
      rw [show K p + 1 + 1 = K p + 2 from rfl] at m2 m4
      rw [e2] at m4
      rw [wt_swap mu n (fun j => cont p j) (fun j => cont (phi p (K p) (I p)) j) (K p) (by omega)]
      · ring
      · simp only [cont]
        rw [e0, show K p + 1 + 1 = K p + 2 from rfl]
        omega
      · simp only [cont]
        rw [show K p + 1 + 1 = K p + 2 from rfl, e2]
        omega
      · intro j h1 h2
        simp only [cont]
        rw [phi_ne _ _ _ _ h2, phi_ne _ _ _ _ (by omega)]
    apply Finset.sum_involution (fun p _ => phi p (K p) (I p))
    · exact hsum
    · intro p hp hne heq
      have := hsum p hp
      rw [heq] at this
      omega
    · exact hmem
    · intro p hp
      have hs := hspec p hp
      obtain ⟨e1, e2⟩ := sel_unique (hKI _ (hmem p hp)) hs.2.1
      rw [e1, e2]
      exact hs.2.2.1
  rw [hz, add_zero, LRCh, ← Finset.filter_filter, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  rw [mem_filter, mem_Ch] at hp
  exact wt_antitone mu n _ (fun i j hij => good_cont hp.1 hp.2 hij)

end LRB

namespace LRB

/-- The free abelian group on Young diagrams. -/
abbrev F := YoungDiagram →₀ ℤ

/-- Basis vectors. -/
noncomputable abbrev e (l : YoungDiagram) : F := Finsupp.single l 1

/-- The operator sending `l` to the sum of `s l`. -/
noncomputable def opOf (s : YoungDiagram → Finset YoungDiagram) : Module.End ℤ F :=
  Finsupp.linearCombination ℤ fun l => ∑ n ∈ s l, e n

open Classical in
theorem opOf_e (s : YoungDiagram → Finset YoungDiagram) (l n : YoungDiagram) :
    opOf s (e l) n = if n ∈ s l then 1 else 0 := by
  simp [opOf, Finsupp.linearCombination_single, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem coeff_expand (X : Module.End ℤ F) (a : F) (n : YoungDiagram) (s : Finset YoungDiagram)
    (h : ∀ t ∉ s, a t * X (e t) n = 0) : X a n = ∑ t ∈ s, a t * X (e t) n := by
  classical
  have h1 : X a = a.sum fun t c => c • X (e t) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    rw [Finsupp.sum, map_sum]
    apply sum_congr rfl
    intro t _
    show X (Finsupp.single t (a t)) = a t • X (e t)
    rw [← map_smul]
    congr 1
    simp
  rw [h1, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_subset (Finset.subset_union_left (s₁ := a.support) (s₂ := s)),
    Finset.sum_subset (Finset.subset_union_right (s₁ := a.support) (s₂ := s))]
  · intro t _ ht; exact h t ht
  · intro t _ ht; rw [Finsupp.notMem_support_iff.1 ht, zero_mul]

theorem end_ext {X Y : Module.End ℤ F} (h : ∀ l n, X (e l) n = Y (e l) n) : X = Y := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  ext n
  exact h l n

open Classical in
/-- Adding a horizontal strip of size `k`. -/
noncomputable def U (k : ℕ) : Module.End ℤ F := opOf fun l => (BB (l.card + k)).filter (hs k l)

open Classical in
/-- Removing a horizontal strip of size `k`. -/
noncomputable def D (k : ℕ) : Module.End ℤ F := opOf fun n => (BB n.card).filter (fun l => hs k l n)

open Classical in
theorem U_e (k : ℕ) (l n : YoungDiagram) : U k (e l) n = if hs k l n then 1 else 0 := by
  rw [U, opOf_e]
  congr 1
  rw [mem_filter, mem_BB]
  apply propext
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨h.2.le, h⟩

theorem hs_card_le {k : ℕ} {l n : YoungDiagram} (h : hs k l n) : l.card ≤ n.card := by
  have := h.2; omega

open Classical in
theorem D_e (k : ℕ) (l n : YoungDiagram) : D k (e n) l = if hs k l n then 1 else 0 := by
  rw [D, opOf_e]
  congr 1
  rw [mem_filter, mem_BB]
  apply propext
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨hs_card_le h, h⟩

open Classical in
theorem count_comm (k m : ℕ) (l n : YoungDiagram) :
    #{t ∈ BB n.card | hs k l t ∧ hs m t n} = #{t ∈ BB n.card | hs m l t ∧ hs k t n} := by
  apply Finset.card_nbij' (fun t => toYD (bkf l t n)) (fun t => toYD (bkf l t n))
  · intro t ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨-, h1, h2⟩ := ht
    obtain ⟨a1, a2, a3, a4⟩ := bk_spec h1.1 h2.1
    have := h1.2; have := h2.2
    refine ⟨card_mono (strip_le a2), ⟨a1, by omega⟩, ⟨a2, by omega⟩⟩
  · intro t ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq] at ht ⊢
    obtain ⟨-, h1, h2⟩ := ht
    obtain ⟨a1, a2, a3, a4⟩ := bk_spec h1.1 h2.1
    have := h1.2; have := h2.2
    refine ⟨card_mono (strip_le a2), ⟨a1, by omega⟩, ⟨a2, by omega⟩⟩
  · intro t ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq] at ht ⊢
    exact (bk_spec ht.2.1.1 ht.2.2.1).2.2.2
  · intro t ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq] at ht ⊢
    exact (bk_spec ht.2.1.1 ht.2.2.1).2.2.2

open Classical in
theorem UU_e (k m : ℕ) (l n : YoungDiagram) :
    (U m * U k) (e l) n = #{t ∈ BB n.card | hs k l t ∧ hs m t n} := by
  rw [Module.End.mul_apply, coeff_expand (U m) (U k (e l)) n (BB n.card)]
  · rw [Finset.card_filter]; push_cast
    apply sum_congr rfl
    intro t _
    rw [U_e, U_e]
    by_cases h1 : hs k l t <;> by_cases h2 : hs m t n <;> simp [h1, h2]
  · intro t ht
    rw [U_e m, if_neg, mul_zero]
    intro h; exact ht (mem_BB.2 (hs_card_le h))

theorem U_comm (k m : ℕ) : U k * U m = U m * U k := by
  classical
  apply end_ext
  intro l n
  rw [UU_e, UU_e, count_comm]

open Classical in
theorem DD_e (k m : ℕ) (l n : YoungDiagram) :
    (D m * D k) (e n) l = #{t ∈ BB n.card | hs m l t ∧ hs k t n} := by
  rw [Module.End.mul_apply, coeff_expand (D m) (D k (e n)) l (BB n.card)]
  · rw [Finset.card_filter]; push_cast
    apply sum_congr rfl
    intro t _
    rw [D_e, D_e]
    by_cases h1 : hs m l t <;> by_cases h2 : hs k t n <;> simp [h1, h2]
  · intro t ht
    rw [D_e k, if_neg, zero_mul]
    intro h; exact ht (mem_BB.2 (hs_card_le h))

theorem D_comm (k m : ℕ) : D k * D m = D m * D k := by
  classical
  apply end_ext
  intro l n
  rw [DD_e, DD_e, count_comm]

open Classical in
theorem count_DU (k m : ℕ) (l n : YoungDiagram) :
    #{t ∈ BB (l.card + m) | hs m l t ∧ hs k n t} =
    #{x ∈ antidiagonal k ×ˢ BB l.card | x.1.2 ≤ m ∧ hs x.1.1 x.2 l ∧ hs (m - x.1.2) x.2 n} := by
  apply Finset.card_nbij'
    (fun t => ((k - (t.rowLen 0 - max (l.rowLen 0) (n.rowLen 0)), t.rowLen 0 - max (l.rowLen 0) (n.rowLen 0)),
      toYD (dnf l n t)))
    (fun x => toYD (upf l n x.2 x.1.2))
  · intro t ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq, mem_product, HasAntidiagonal.mem_antidiagonal] at ht ⊢
    obtain ⟨-, h1, h2⟩ := ht
    obtain ⟨a1, a2, a3, a4⟩ := dn_spec h1.1 h2.1
    have := h1.2; have := h2.2
    have := card_mono (strip_le a1); have := card_mono (strip_le a2)
    refine ⟨⟨by omega, by omega⟩, by omega, ⟨a1, by omega⟩, ⟨a2, by omega⟩⟩
  · rintro ⟨⟨i, j⟩, t⟩ ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq, mem_product, HasAntidiagonal.mem_antidiagonal] at ht ⊢
    obtain ⟨⟨h0, h0'⟩, hj, h1, h2⟩ := ht
    obtain ⟨a1, a2, a3, a4, a5⟩ := up_spec j h1.1 h2.1
    have := h1.2; have := h2.2
    refine ⟨by omega, ⟨a1, by omega⟩, ⟨a2, by omega⟩⟩
  · intro t ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq] at ht
    exact (dn_spec ht.2.1.1 ht.2.2.1).2.2.2
  · rintro ⟨⟨i, j⟩, t⟩ ht
    simp only [coe_filter, mem_BB, Set.mem_ofPred_eq, mem_product, HasAntidiagonal.mem_antidiagonal] at ht
    obtain ⟨⟨h0, h0'⟩, hj, h1, h2⟩ := ht
    obtain ⟨a1, a2, a3, a4, a5⟩ := up_spec j h1.1 h2.1
    simp only [a4, a5]
    rw [show k - j = i by omega]

open Classical in
theorem DU_e (k m : ℕ) (l n : YoungDiagram) :
    (D k * U m) (e l) n = #{t ∈ BB (l.card + m) | hs m l t ∧ hs k n t} := by
  rw [Module.End.mul_apply, coeff_expand (D k) (U m (e l)) n (BB (l.card + m))]
  · rw [Finset.card_filter]; push_cast
    apply sum_congr rfl
    intro t _
    rw [U_e, D_e]
    by_cases h1 : hs m l t <;> by_cases h2 : hs k n t <;> simp [h1, h2]
  · intro t ht
    rw [U_e m, if_neg, zero_mul]
    intro h; exact ht (mem_BB.2 h.2.le)

open Classical in
theorem UD_e (i m : ℕ) (l n : YoungDiagram) :
    (U m * D i) (e l) n = #{t ∈ BB l.card | hs i t l ∧ hs m t n} := by
  rw [Module.End.mul_apply, coeff_expand (U m) (D i (e l)) n (BB l.card)]
  · rw [Finset.card_filter]; push_cast
    apply sum_congr rfl
    intro t _
    rw [U_e, D_e]
    by_cases h1 : hs i t l <;> by_cases h2 : hs m t n <;> simp [h1, h2]
  · intro t ht
    rw [D_e i, if_neg, zero_mul]
    intro h; exact ht (mem_BB.2 (hs_card_le h))

theorem DU (k m : ℕ) : D k * U m =
    ∑ x ∈ antidiagonal k, if x.2 ≤ m then U (m - x.2) * D x.1 else 0 := by
  classical
  apply end_ext
  intro l n
  rw [DU_e, count_DU, Finset.card_filter, Finset.sum_product, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  push_cast
  apply sum_congr rfl
  intro x _
  split_ifs with h
  · rw [UD_e, Finset.card_filter]; push_cast
    apply sum_congr rfl
    intro t _
    simp [h]
  · simp [h]

/-- Product of the operators `U (v 0)`, ..., `U (v (n-1))`. -/
noncomputable def Uprod : ℕ → (ℕ → ℕ) → Module.End ℤ F
  | 0, _ => 1
  | (n + 1), v => U (v n) * Uprod n v

theorem Uprod_mem (n : ℕ) (v : ℕ → ℕ) : Uprod n v ∈ Algebra.adjoin ℤ (Set.range U) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) ih

open Classical in
theorem Uprod_e (n : ℕ) (v : ℕ → ℕ) (lam nu : YoungDiagram) :
    Uprod n v (e lam) nu =
      #{p ∈ Ch n lam nu | ∀ j < n, (p (j + 1)).card = (p j).card + v j} := by
  induction n generalizing nu with
  | zero =>
    simp only [Uprod, Module.End.one_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      symm
      norm_cast
      rw [Finset.card_eq_one]
      refine ⟨fun _ => lam, ?_⟩
      ext p
      rw [mem_filter, mem_Ch, mem_singleton]
      constructor
      · rintro ⟨h, -⟩; funext j; exact h.2.1 j (Nat.zero_le _)
      · rintro rfl; exact ⟨⟨rfl, fun _ _ => rfl, fun _ => strip_refl _⟩, fun j hj => absurd hj (by omega)⟩
    · symm
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp _
      rw [mem_Ch] at hp
      exact h (hp.1.symm.trans (hp.2.1 0 le_rfl))
  | succ n ih =>
    rw [Uprod, Module.End.mul_apply, coeff_expand _ _ nu (BB nu.card)]
    · rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p n) (t := BB nu.card)]
      · push_cast
        apply sum_congr rfl
        intro t _
        rw [ih, U_e]
        split_ifs with h
        · rw [mul_one]
          norm_cast
          apply Finset.card_nbij' (fun p j => if j ≤ n then p j else nu) (fun p j => if j ≤ n then p j else t)
          · intro p hp
            simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_Ch] at hp ⊢
            obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
            have hn : p n = t := h2 n le_rfl
            refine ⟨⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩, by simp [hn]⟩
            · intro j hj; beta_reduce; rw [if_neg (by omega)]
            · intro j
              beta_reduce
              by_cases c1 : j + 1 ≤ n
              · rw [if_pos (by omega), if_pos c1]; exact h3 j
              · by_cases c2 : j = n
                · subst c2; rw [if_pos le_rfl, if_neg (by omega), hn]; exact h.1
                · rw [if_neg (by omega), if_neg (by omega)]; exact strip_refl _
            · intro j hj
              beta_reduce
              by_cases c1 : j + 1 ≤ n
              · rw [if_pos c1, if_pos (by omega)]; exact h4 j (by omega)
              · obtain rfl : j = n := by omega
                rw [if_pos le_rfl, if_neg (by omega), hn]; exact h.2
          · intro p hp
            simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_Ch] at hp ⊢
            obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, hn⟩ := hp
            refine ⟨⟨by simp [h1], ?_, ?_⟩, ?_⟩
            · intro j hj
              beta_reduce
              split_ifs with c
              · obtain rfl : j = n := by omega
                exact hn
              · rfl
            · intro j
              beta_reduce
              by_cases c1 : j + 1 ≤ n
              · rw [if_pos (by omega), if_pos c1]; exact h3 j
              · by_cases c2 : j = n
                · subst c2; rw [if_pos le_rfl, if_neg (by omega), hn]; exact strip_refl _
                · rw [if_neg (by omega), if_neg (by omega)]; exact strip_refl _
            · intro j hj
              beta_reduce
              rw [if_pos (by omega), if_pos (by omega)]; exact h4 j (by omega)
          · intro p hp
            simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_Ch] at hp
            funext j
            by_cases c : j ≤ n
            · simp [c]
            · simp [c]; exact (hp.1.2.1 j (by omega)).symm
          · intro p hp
            simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_Ch] at hp
            funext j
            by_cases c : j ≤ n
            · simp [c]
            · simp [c]; exact (hp.1.1.2.1 j (by omega)).symm
        · rw [mul_zero]
          symm
          norm_cast
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hpt
          rw [mem_filter, mem_Ch] at hp
          apply h
          have e1 := hp.1.2.1 (n + 1) le_rfl
          have e2 := hp.1.2.2 n
          have e3 := hp.2 n (by omega)
          rw [e1, hpt] at e2 e3
          exact ⟨e2, e3⟩
      · intro p hp
        have hp' : p ∈ _ := hp
        rw [Finset.mem_coe, mem_filter, mem_Ch] at hp'
        exact mem_BB.2 (card_mono (hp'.1.le_nu n))
    · intro t ht
      rw [U_e, if_neg, mul_zero]
      intro h; exact ht (mem_BB.2 (hs_card_le h))

/-- Extension by zero. -/
def extv {n : ℕ} (v : Fin n → ℕ) (j : ℕ) : ℕ := if h : j < n then v ⟨j, h⟩ else 0

theorem extv_apply {n : ℕ} (v : Fin n → ℕ) (j : Fin n) : extv v j = v j := by
  simp [extv]

open Classical in
/-- The operator of the Littlewood-Richardson rule belongs to the algebra generated by the `U k`. -/
theorem LR_op (n : ℕ) (mu : YoungDiagram) : ∃ X ∈ Algebra.adjoin ℤ (Set.range U),
    ∀ lam nu, X (e lam) nu = #(LRCh n lam mu nu) := by
  refine ⟨∑ v ∈ Fintype.piFinset (fun _ : Fin n => range (mu.rowLen 0 + n + 1)), wt mu n v • Uprod n (extv v),
    sum_mem fun v _ => Subalgebra.smul_mem _ (Uprod_mem _ _) _, ?_⟩
  intro lam nu
  rw [← signed_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, Uprod_e, Finset.card_filter]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [mem_Ch] at hp
  have hiff : ∀ v : Fin n → ℕ, (∀ j < n, (p (j + 1)).card = (p j).card + extv v j) ↔ v = fun j : Fin n => cont p j := by
    intro v
    constructor
    · intro h
      funext j
      have := h j j.isLt
      rw [extv_apply] at this
      show v j = (p (j.val + 1)).card - (p j.val).card
      omega
    · rintro rfl j hj
      have := card_mono (strip_le (hp.2.2 j))
      simp only [extv, hj, dif_pos, cont]; omega
  simp only [hiff]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra hc
    apply h
    obtain ⟨w, hw⟩ := wt_ne_zero (Ne.symm hc)
    rw [Fintype.mem_piFinset]
    intro j
    rw [mem_range]
    have := hw j
    have := mu.rowLen_anti _ _ (Nat.zero_le (w j).val)
    have := (w j).isLt
    omega

end LRB

namespace LRB

theorem comm_of_gen {g : ℕ → Module.End ℤ F} (hg : ∀ k m, g k * g m = g m * g k)
    {X Y : Module.End ℤ F} (hX : X ∈ Algebra.adjoin ℤ (Set.range g))
    (hY : Y ∈ Algebra.adjoin ℤ (Set.range g)) : X * Y = Y * X := by
  have h1 : Algebra.adjoin ℤ (Set.range g) ≤ Subalgebra.centralizer ℤ (Set.range g) := by
    apply Algebra.adjoin_le
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨m, rfl⟩
    exact hg m k
  have h2 : Algebra.adjoin ℤ (Set.range g) ≤
      Subalgebra.centralizer ℤ (Algebra.adjoin ℤ (Set.range g) : Set (Module.End ℤ F)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro Z hZ
    exact ((Subalgebra.mem_centralizer_iff ℤ).1 (h1 hZ) _ ⟨k, rfl⟩).symm
  exact (Subalgebra.mem_centralizer_iff ℤ).1 (h2 hY) X hX

theorem exists_dual {X : Module.End ℤ F} (hX : X ∈ Algebra.adjoin ℤ (Set.range U)) :
    ∃ Y ∈ Algebra.adjoin ℤ (Set.range D), ∀ l n, Y (e n) l = X (e l) n := by
  classical
  induction hX using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine ⟨D k, Algebra.subset_adjoin ⟨k, rfl⟩, fun l n => ?_⟩
    rw [D_e, U_e]
  | algebraMap r =>
    refine ⟨algebraMap ℤ _ r, Subalgebra.algebraMap_mem _ r, fun l n => ?_⟩
    simp only [Module.algebraMap_end_apply, Finsupp.smul_apply, Finsupp.single_apply]
    congr 1
    simp only [eq_comm]
  | add x y _ _ hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    refine ⟨x' + y', add_mem h1 h3, fun l n => ?_⟩
    simp only [LinearMap.add_apply, Finsupp.add_apply, h2, h4]
  | mul x y _ _ hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    refine ⟨y' * x', mul_mem h3 h1, fun l n => ?_⟩
    rw [Module.End.mul_apply, Module.End.mul_apply,
      coeff_expand x (y (e l)) n ((y (e l)).support ∪ (x' (e n)).support),
      coeff_expand y' (x' (e n)) l ((y (e l)).support ∪ (x' (e n)).support)]
    · apply sum_congr rfl
      intro t _
      rw [h2, h4, mul_comm]
    · intro t ht
      rw [mem_union, not_or] at ht
      rw [Finsupp.notMem_support_iff.1 ht.2, zero_mul]
    · intro t ht
      rw [mem_union, not_or] at ht
      rw [Finsupp.notMem_support_iff.1 ht.1, zero_mul]

theorem card_bot' : (⊥ : YoungDiagram).card = 0 := by
  rw [card_eq_ps ⊥ 0 (fun M _ => rl_bot M), ps_zero]

theorem eq_bot_of_card {p : YoungDiagram} (h : p.card = 0) : p = ⊥ := by
  apply rl_ext
  intro i
  rw [rl_bot]
  obtain ⟨N, hN⟩ := rl_zero p
  rw [card_eq_ps p (N + i + 1) (fun M hM => hN M (by omega))] at h
  exact Finset.sum_eq_zero_iff.1 h i (mem_range.2 (by omega))

open Classical in
theorem D_bot (i : ℕ) : D i (e ⊥) = if i = 0 then e ⊥ else 0 := by
  ext l
  rw [D_e]
  have : hs i l ⊥ ↔ i = 0 ∧ l = ⊥ := by
    constructor
    · intro h
      have := h.2
      rw [card_bot'] at this
      exact ⟨by omega, eq_bot_of_card (by omega)⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨strip_refl _, rfl⟩
  simp only [this]
  by_cases h1 : i = 0
  · rw [if_pos h1, Finsupp.single_apply]
    simp only [h1, true_and, eq_comm]
  · simp [h1]

theorem DU_bot (j m : ℕ) : D j (U m (e ⊥)) = if j ≤ m then U (m - j) (e ⊥) else 0 := by
  classical
  have := congrArg (fun X : Module.End ℤ F => X (e ⊥)) (DU j m)
  simp only [Module.End.mul_apply, LinearMap.sum_apply] at this
  rw [this, Finset.sum_eq_single (0, j)]
  · split_ifs with h
    · rw [Module.End.mul_apply, D_bot, if_pos rfl]
    · rfl
  · rintro ⟨a, b⟩ hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    have ha : a ≠ 0 := by
      rintro rfl
      apply hne
      simp only at hab
      rw [← hab, zero_add]
    split_ifs with h
    · rw [Module.End.mul_apply, D_bot, if_neg ha, map_zero]
    · rfl
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (zero_add j)) h

theorem triple_sum {M : Type*} [AddCommMonoid M] (k : ℕ) (G : ℕ → ℕ → ℕ → M) :
    ∑ x ∈ antidiagonal k, ∑ y ∈ antidiagonal x.1, G y.1 y.2 x.2 =
    ∑ x ∈ antidiagonal k, ∑ y ∈ antidiagonal x.2, G x.1 y.1 y.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩ <;> (try dsimp only at *) <;> omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩ <;> (try dsimp only at *) <;> omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    obtain ⟨h1, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    obtain ⟨h1, rfl⟩ := h
    rfl
  · intro x _; rfl

set_option maxHeartbeats 1000000 in
open Classical in
theorem alg_main (c : YoungDiagram → YoungDiagram → YoungDiagram → ℕ)
    (h1 : ∀ mu, ∃ X ∈ Algebra.adjoin ℤ (Set.range U), ∀ lam nu, X (e lam) nu = c lam mu nu)
    (h2 : ∀ mu nu, c ⊥ mu nu = if mu = nu then 1 else 0)
    (h3 : ∀ lam mu, c lam mu ⊥ = if lam = ⊥ ∧ mu = ⊥ then 1 else 0)
    (h4 : ∀ lam mu nu, c lam mu nu ≠ 0 → nu.card = lam.card + mu.card)
    (kap lam mu nu : YoungDiagram) (N : ℕ) (hN : mu.card + nu.card ≤ N) :
    ∑ rho ∈ BB N, c kap lam rho * c mu nu rho =
    ∑ x ∈ BB N ×ˢ BB N ×ˢ BB N ×ˢ BB N,
      c x.1 x.2.1 kap * (c x.2.2.1 x.2.2.2 lam * (c x.1 x.2.2.1 mu * c x.2.1 x.2.2.2 nu)) := by
  choose S hS hSc using h1
  have hT : ∀ mu, ∃ Y ∈ Algebra.adjoin ℤ (Set.range D), ∀ l n, Y (e n) l = c l mu n := by
    intro mu
    obtain ⟨Y, hY, hY'⟩ := exists_dual (hS mu)
    exact ⟨Y, hY, fun l n => by rw [hY', hSc]⟩
  choose T hT hTc using hT
  have commU : ∀ {X Y}, X ∈ Algebra.adjoin ℤ (Set.range U) → Y ∈ Algebra.adjoin ℤ (Set.range U) →
    X * Y = Y * X := fun h h' => comm_of_gen U_comm h h'
  have commD : ∀ {X Y}, X ∈ Algebra.adjoin ℤ (Set.range D) → Y ∈ Algebra.adjoin ℤ (Set.range D) →
    X * Y = Y * X := fun h h' => comm_of_gen D_comm h h'
  have hSbot : ∀ m, S m (e ⊥) = e m := by
    intro m
    ext n
    rw [hSc, h2, Finsupp.single_apply]
    push_cast
    rfl
  have hccomm : ∀ l m n, c l m n = c m l n := by
    intro l m n
    have := congrArg (fun X : Module.End ℤ F => X (e ⊥) n) (commU (hS m) (hS l))
    simp only [Module.End.mul_apply, hSbot, hSc] at this
    exact_mod_cast this
  obtain ⟨Φ, Φe⟩ : ∃ Φ : F →ₗ[ℤ] Module.End ℤ F, ∀ m, Φ (e m) = S m :=
    ⟨Finsupp.linearCombination ℤ S, fun m => by simp [Finsupp.linearCombination_single]⟩
  have Φmem : ∀ b, Φ b ∈ Algebra.adjoin ℤ (Set.range U) := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single m r =>
      have : (Finsupp.single m r : F) = r • e m := by simp
      rw [this, map_smul, Φe]
      exact Subalgebra.smul_mem _ (hS m) r
  have Φbot : ∀ b, Φ b (e ⊥) = b := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero]; rfl
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg]
    | single m r =>
      have : (Finsupp.single m r : F) = r • e m := by simp
      rw [this, map_smul, Φe, LinearMap.smul_apply, hSbot]
  have Φof : ∀ X ∈ Algebra.adjoin ℤ (Set.range U), Φ (X (e ⊥)) = X := by
    intro X hX
    apply end_ext
    intro l n
    have e1 := congrArg (fun Z : Module.End ℤ F => Z (e ⊥) n) (commU (Φmem (X (e ⊥))) (hS l))
    have e2 := congrArg (fun Z : Module.End ℤ F => Z (e ⊥) n) (commU hX (hS l))
    simp only [Module.End.mul_apply, hSbot, Φbot] at e1 e2
    rw [e1, e2]
  have Φmul : ∀ c b, Φ (Φ c b) = Φ c * Φ b := by
    intro c b
    have := Φof (Φ c * Φ b) (mul_mem (Φmem c) (Φmem b))
    rw [Module.End.mul_apply, Φbot] at this
    exact this
  have leib : ∀ X ∈ Algebra.adjoin ℤ (Set.range U), ∀ k a,
      D k (X a) = ∑ x ∈ antidiagonal k, Φ (D x.2 (X (e ⊥))) (D x.1 a) := by
    intro X hX
    induction hX using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      intro k a
      have := congrArg (fun X : Module.End ℤ F => X a) (DU k m)
      simp only [Module.End.mul_apply, LinearMap.sum_apply] at this
      rw [this]
      apply sum_congr rfl
      intro x _
      rw [DU_bot]
      split_ifs with h
      · rw [Φof _ (Algebra.subset_adjoin ⟨_, rfl⟩)]; rfl
      · rw [map_zero]; rfl
    | algebraMap r =>
      intro k a
      rw [Finset.sum_eq_single (k, 0)]
      · simp only
        have h0 : D 0 ((algebraMap ℤ (Module.End ℤ F) r) (e ⊥)) = (algebraMap ℤ (Module.End ℤ F) r) (e ⊥) := by
          rw [Module.algebraMap_end_apply, map_smul, D_bot, if_pos rfl]
        rw [h0, Φof _ (Subalgebra.algebraMap_mem _ r)]
        rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
      · rintro ⟨i, j⟩ hij hne
        have hj : j ≠ 0 := by
          rintro rfl
          rw [HasAntidiagonal.mem_antidiagonal] at hij
          apply hne
          simp only at hij
          rw [← hij, add_zero]
        simp only
        rw [Module.algebraMap_end_apply, map_smul, D_bot, if_neg hj, smul_zero, map_zero]
        rfl
      · intro h
        exact absurd (HasAntidiagonal.mem_antidiagonal.2 (add_zero k)) h
    | add x y _ _ hx hy =>
      intro k a
      rw [LinearMap.add_apply, map_add, hx, hy, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro z _
      rw [LinearMap.add_apply, map_add, map_add, LinearMap.add_apply]
    | mul x y hx' hy' hx hy =>
      intro k a
      rw [Module.End.mul_apply, hx]
      have l1 : ∀ z ∈ antidiagonal k, Φ (D z.2 (x (e ⊥))) (D z.1 (y a)) =
          ∑ w ∈ antidiagonal z.1, Φ (D z.2 (x (e ⊥))) (Φ (D w.2 (y (e ⊥))) (D w.1 a)) := by
        intro z _
        rw [hy, map_sum]
      have l2 : ∀ z ∈ antidiagonal k, Φ (D z.2 ((x * y) (e ⊥))) (D z.1 a) =
          ∑ w ∈ antidiagonal z.2, Φ (D w.2 (x (e ⊥))) (Φ (D w.1 (y (e ⊥))) (D z.1 a)) := by
        intro z _
        rw [Module.End.mul_apply, hx, map_sum, LinearMap.sum_apply]
        apply sum_congr rfl
        intro w _
        rw [Φmul]; rfl
      rw [sum_congr rfl l1, sum_congr rfl l2]
      exact triple_sum k (fun i j l => Φ (D l (x (e ⊥))) (Φ (D j (y (e ⊥))) (D i a)))
  obtain ⟨Sp, hSp⟩ : ∃ Sp : Submodule ℤ (F → F → F), Sp = Submodule.span ℤ
    {w | ∃ Y ∈ Algebra.adjoin ℤ (Set.range D), ∃ Z ∈ Algebra.adjoin ℤ (Set.range D),
      w = fun a b => Φ (Z b) (Y a)} := ⟨_, rfl⟩
  have hclosed : ∀ X ∈ Algebra.adjoin ℤ (Set.range D), ∀ w ∈ Sp, (fun a b => X (w a b)) ∈ Sp := by
    intro X hX
    induction hX using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      intro w hw
      rw [hSp] at hw ⊢
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨Y, hY, Z, hZ, hw⟩ := hw
        have : (fun a b => D k (w a b)) =
            ∑ x ∈ antidiagonal k, fun a b => Φ ((D x.2 * Z) b) ((D x.1 * Y) a) := by
          funext a b
          rw [Finset.sum_apply, Finset.sum_apply, hw, leib _ (Φmem _), Φbot]
          simp only [Module.End.mul_apply]
        rw [this]
        apply sum_mem
        intro x _
        apply Submodule.subset_span
        exact ⟨D x.1 * Y, mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) hY, D x.2 * Z,
          mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) hZ, rfl⟩
      | zero =>
        have : (fun a b => D k ((0 : F → F → F) a b)) = 0 := by
          funext a b; simp only [Pi.zero_apply, map_zero]
        rw [this]; exact zero_mem _
      | add u v _ _ hu hv =>
        have : (fun a b => D k ((u + v) a b)) = (fun a b => D k (u a b)) + (fun a b => D k (v a b)) := by
          funext a b; simp only [Pi.add_apply, map_add]
        rw [this]; exact add_mem hu hv
      | smul r u _ hu =>
        have : (fun a b => D k ((r • u) a b)) = r • (fun a b => D k (u a b)) := by
          funext a b; simp only [Pi.smul_apply, map_smul]
        rw [this]; exact Submodule.smul_mem _ _ hu
    | algebraMap r =>
      intro w hw
      have : (fun a b => (algebraMap ℤ (Module.End ℤ F) r) (w a b)) = r • w := by
        funext a b
        rw [Module.algebraMap_end_apply]; rfl
      rw [this]; exact Submodule.smul_mem _ _ hw
    | add x y _ _ hx hy =>
      intro w hw
      have : (fun a b => (x + y) (w a b)) = (fun a b => x (w a b)) + (fun a b => y (w a b)) := by
        funext a b; rfl
      rw [this]; exact add_mem (hx w hw) (hy w hw)
    | mul x y _ _ hx hy =>
      intro w hw
      exact hx _ (hy w hw)
  have hm_mem : (fun a b => Φ b a) ∈ Sp := by
    rw [hSp]
    exact Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, rfl⟩
  have coefBot : ∀ s a, T s a ⊥ = a s := by
    intro s a
    rw [coeff_expand (T s) a ⊥ a.support]
    · simp only [hTc, h2]
      push_cast
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact (Finsupp.notMem_support_iff.1 h).symm
    · intro t ht; rw [Finsupp.notMem_support_iff.1 ht, zero_mul]
  have mulBot : ∀ a b, Φ b a ⊥ = a ⊥ * b ⊥ := by
    intro a b
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero]; simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
    | single t r =>
      have : (Finsupp.single t r : F) = r • e t := by simp
      rw [this, map_smul, Φe, LinearMap.smul_apply, Finsupp.smul_apply]
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [map_add, Finsupp.add_apply, smul_add, hf, hg, Finsupp.add_apply]; ring
      | single u q =>
        have : (Finsupp.single u q : F) = q • e u := by simp
        rw [this, map_smul, Finsupp.smul_apply, hSc, h3]
        simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases c1 : u = ⊥ <;> by_cases c2 : t = ⊥ <;> simp [c1, c2] <;> ring
  have coefY : ∀ Y ∈ Algebra.adjoin ℤ (Set.range D), ∀ t s, t.card ≤ N →
      (Y (e t)) s = ∑ u ∈ BB N, (c s u t : ℤ) * (Y (e u)) ⊥ := by
    intro Y hY t s ht
    rw [← coefBot s (Y (e t)), ← Module.End.mul_apply, commD (hT s) hY, Module.End.mul_apply,
      coeff_expand Y (T s (e t)) ⊥ (BB N)]
    · apply sum_congr rfl
      intro u _
      rw [hTc, hccomm]
    · intro u hu
      rw [hTc]
      have : c u s t = 0 := by
        by_contra hc
        have := h4 _ _ _ hc
        exact hu (mem_BB.2 (by omega))
      rw [this]; simp
  have bil : ∀ a b : F, (∀ s, s ∉ BB N → a s = 0) → (∀ s, s ∉ BB N → b s = 0) → ∀ n,
      Φ b a n = ∑ s ∈ BB N, ∑ t ∈ BB N, a s * b t * (c s t n : ℤ) := by
    intro a b ha hb n
    rw [coeff_expand (Φ b) a n (BB N) (fun t ht => by rw [ha t ht, zero_mul])]
    apply sum_congr rfl
    intro s _
    have : Φ b (e s) n = ∑ t ∈ BB N, b t * (c s t n : ℤ) := by
      have hb' : b = ∑ t ∈ BB N, b t • e t := by
        ext u
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · exact hb u h
      conv_lhs => rw [hb']
      rw [map_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
      apply sum_congr rfl
      intro t _
      rw [map_smul, Φe, LinearMap.smul_apply, Finsupp.smul_apply, hSc, smul_eq_mul]
    rw [this, Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    ring
  have key : ∀ w ∈ Sp, w (e mu) (e nu) kap = ∑ x ∈ BB N ×ˢ BB N ×ˢ BB N ×ˢ BB N,
      (w (e x.2.2.1) (e x.2.2.2)) ⊥ * ((c x.1 x.2.2.1 mu : ℤ) * c x.2.1 x.2.2.2 nu * c x.1 x.2.1 kap) := by
    intro w hw
    rw [hSp] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨Y, hY, Z, hZ, hw⟩ := hw
      have supp : ∀ Y ∈ Algebra.adjoin ℤ (Set.range D), ∀ t, t.card ≤ N → ∀ s, s ∉ BB N → (Y (e t)) s = 0 := by
        intro Y hY t ht s hs
        rw [coefY Y hY t s ht]
        apply Finset.sum_eq_zero
        intro u _
        have : c s u t = 0 := by
          by_contra hc
          have := h4 _ _ _ hc
          exact hs (mem_BB.2 (by omega))
        rw [this]; simp
      rw [hw, bil _ _ (supp Y hY mu (by omega)) (supp Z hZ nu (by omega)), Finset.sum_product]
      apply sum_congr rfl
      intro s1 _
      rw [Finset.sum_product]
      apply sum_congr rfl
      intro s2 _
      rw [Finset.sum_product, coefY Y hY mu s1 (by omega), coefY Z hZ nu s2 (by omega), Finset.sum_mul_sum,
        Finset.sum_mul]
      apply sum_congr rfl
      intro s3 _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro s4 _
      simp only
      rw [mulBot]
      ring
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply, Finsupp.add_apply, hu, hv, add_mul, Finset.sum_add_distrib]
    | smul r u _ hu =>
      simp only [Pi.smul_apply, Finsupp.smul_apply, hu, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have fin := key _ (hclosed (T lam) (hT lam) _ hm_mem)
  simp only [Φe, coefBot, hSc] at fin
  rw [coeff_expand (T lam) (S nu (e mu)) kap (BB N)] at fin
  · simp only [hSc, hTc] at fin
    have fin' : ((∑ rho ∈ BB N, c kap lam rho * c mu nu rho : ℕ) : ℤ) =
      ((∑ x ∈ BB N ×ˢ BB N ×ˢ BB N ×ˢ BB N,
        c x.1 x.2.1 kap * (c x.2.2.1 x.2.2.2 lam * (c x.1 x.2.2.1 mu * c x.2.1 x.2.2.2 nu)) : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun rho _ => mul_comm (c kap lam rho : ℤ) (c mu nu rho)), fin]
      apply sum_congr rfl
      intro x _
      ring
    exact_mod_cast fin'
  · intro t ht
    rw [hSc]
    have : c mu nu t = 0 := by
      by_contra hc
      have := h4 _ _ _ hc
      exact ht (mem_BB.2 (by omega))
    rw [this]; simp

end LRB

namespace LRB
open OMA.S_mo_87328_c2

theorem mem_skew {lam nu : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ skewCells lam nu ↔ (i, j) ∈ nu ∧ (i, j) ∉ lam := by
  simp [skewCells, YoungDiagram.mem_cells]

/-- The chain `p` records the filling `f`. -/
def Key (lam nu : YoungDiagram) (f : ℕ → ℕ → ℕ) (p : ℕ → YoungDiagram) : Prop :=
  ∀ k i j, (i, j) ∈ p k ↔ (i, j) ∈ lam ∨ ((i, j) ∈ skewCells lam nu ∧ f i j < k)

/-- Number of entries `k` above row `i`. -/
def cn (lam nu : YoungDiagram) (f : ℕ → ℕ → ℕ) (k i : ℕ) : ℕ :=
  #{c ∈ skewCells lam nu | f c.1 c.2 = k ∧ c.1 < i}

theorem key_card {lam nu : YoungDiagram} {f : ℕ → ℕ → ℕ} {p : ℕ → YoungDiagram} (h : Key lam nu f p)
    (k : ℕ) : (p (k + 1)).card = (p k).card + #{c ∈ skewCells lam nu | f c.1 c.2 = k} := by
  show #(p (k + 1)).cells = #(p k).cells + _
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨i, j⟩
    rw [mem_union, YoungDiagram.mem_cells, YoungDiagram.mem_cells, h, h, mem_filter]
    simp only
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hk : f i j = k
        · exact Or.inr ⟨h1, hk⟩
        · exact Or.inl (Or.inr ⟨h1, by omega⟩)
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    rw [YoungDiagram.mem_cells, h] at h1
    rw [mem_filter, mem_skew] at h2
    rcases h1 with h1 | ⟨_, h1⟩
    · exact h2.1.2 h1
    · have := h2.2; simp only at this; omega

theorem key_ps {lam nu : YoungDiagram} {f : ℕ → ℕ → ℕ} {p : ℕ → YoungDiagram} (h : Key lam nu f p)
    (k r : ℕ) : ps (p (k + 1)) r = ps (p k) r + cn lam nu f k r := by
  rw [ps_eq, ps_eq, cn, ← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨i, j⟩
    rw [mem_union, mem_filter, mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_cells, h, h, mem_filter]
    simp only
    constructor
    · rintro ⟨h | ⟨h1, h2⟩, h3⟩
      · exact Or.inl ⟨Or.inl h, h3⟩
      · by_cases hk : f i j = k
        · exact Or.inr ⟨h1, hk, h3⟩
        · exact Or.inl ⟨Or.inr ⟨h1, by omega⟩, h3⟩
    · rintro (⟨h | ⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl h, h3⟩
      · exact ⟨Or.inr ⟨h1, by omega⟩, h3⟩
      · exact ⟨Or.inr ⟨h1, by omega⟩, h3⟩
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    rw [mem_filter, YoungDiagram.mem_cells, h] at h1
    rw [mem_filter, mem_skew] at h2
    rcases h1.1 with h1 | ⟨_, h1⟩
    · exact h2.1.2 h1
    · have := h2.2.1; simp only at this; omega

theorem key_bad {lam nu : YoungDiagram} {f : ℕ → ℕ → ℕ} {p : ℕ → YoungDiagram} (h : Key lam nu f p)
    (k i : ℕ) : ¬ Badp p k i ↔ cn lam nu f (k + 1) (i + 1) ≤ cn lam nu f k i := by
  unfold Badp Bad
  have h1 := key_ps h (k + 1) (i + 1)
  have h2 := key_ps h k i
  rw [show k + 1 + 1 = k + 2 from rfl] at h1
  omega

theorem key_ballot {lam nu : YoungDiagram} {f : ℕ → ℕ → ℕ} {p : ℕ → YoungDiagram} (h : Key lam nu f p) :
    (∀ i j k, (Finset.card {c ∈ readUpTo lam nu i j | f c.1 c.2 = k + 1}) ≤
      Finset.card {c ∈ readUpTo lam nu i j | f c.1 c.2 = k}) ↔ ∀ k i, ¬ Badp p k i := by
  constructor
  · intro hb k i
    rw [key_bad h]
    refine le_trans ?_ ((hb i ((p (k + 1)).rowLen i) k).trans ?_)
    · apply card_le_card
      rintro ⟨a, b⟩ hc
      simp only [mem_filter, readUpTo] at hc ⊢
      refine ⟨⟨hc.1, ?_⟩, hc.2.1⟩
      by_cases ha : a < i
      · exact Or.inl ha
      · right
        have hai : a = i := by omega
        subst hai
        refine ⟨rfl, ?_⟩
        by_contra hlt
        have := (h _ _ _).1 (mem_iff_lt_rowLen.2 (not_le.1 hlt))
        rcases this with h1 | ⟨_, h1⟩
        · exact (mem_skew.1 hc.1).2 h1
        · omega
    · apply card_le_card
      rintro ⟨a, b⟩ hc
      simp only [mem_filter, readUpTo] at hc ⊢
      refine ⟨hc.1.1, hc.2, ?_⟩
      rcases hc.1.2 with ha | ⟨rfl, hb⟩
      · exact ha
      · exfalso
        have : (a, b) ∈ p (k + 1) := (h _ _ _).2 (Or.inr ⟨hc.1.1, by omega⟩)
        have := mem_iff_lt_rowLen.1 this
        omega
  · intro hb i j k
    refine le_trans ?_ (((key_bad h k i).1 (hb k i)).trans ?_)
    · apply card_le_card
      rintro ⟨a, b⟩ hc
      simp only [mem_filter, readUpTo] at hc ⊢
      exact ⟨hc.1.1, hc.2, by omega⟩
    · apply card_le_card
      rintro ⟨a, b⟩ hc
      simp only [mem_filter, readUpTo] at hc ⊢
      exact ⟨⟨hc.1, Or.inl hc.2.2⟩, hc.2.1⟩

theorem key_unique {lam nu : YoungDiagram} {f : ℕ → ℕ → ℕ} {p q : ℕ → YoungDiagram}
    (h : Key lam nu f p) (h' : Key lam nu f q) : p = q := by
  funext k
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, h, h']

/-- The cells with entry less than `k`, together with `lam`. -/
def shp {lam mu nu : YoungDiagram} (t : LR lam mu nu) (k : ℕ) : YoungDiagram where
  cells := lam.cells ∪ {c ∈ skewCells lam nu | t.entry c.1 c.2 < k}
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hc
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.1 hle
    rw [Finset.mem_coe, mem_union, YoungDiagram.mem_cells, mem_filter] at hc ⊢
    simp only at hc ⊢
    by_cases hl : (i', j') ∈ lam
    · exact Or.inl hl
    · right
      rcases hc with hc | ⟨hc, hk⟩
      · exact absurd (lam.up_left_mem hi hj hc) hl
      · rw [mem_skew] at hc
        have h1 : (i', j') ∈ skewCells lam nu := mem_skew.2 ⟨nu.up_left_mem hi hj hc.1, hl⟩
        have h2 : (i', j) ∈ skewCells lam nu :=
          mem_skew.2 ⟨nu.up_left_mem hi le_rfl hc.1, fun h => hl (lam.up_left_mem le_rfl hj h)⟩
        have e1 : t.entry i' j' ≤ t.entry i' j := by
          rcases hj.eq_or_lt with rfl | hj
          · exact le_rfl
          · exact t.row_weak _ _ _ hj h1 h2
        have e2 : t.entry i' j ≤ t.entry i j := by
          rcases hi.eq_or_lt with rfl | hi
          · exact le_rfl
          · exact (t.col_strict _ _ _ hi h2 (mem_skew.2 hc)).le
        exact ⟨h1, by omega⟩

theorem shp_key {lam mu nu : YoungDiagram} (t : LR lam mu nu) : Key lam nu t.entry (shp t) := by
  intro k i j
  rw [← YoungDiagram.mem_cells]
  simp only [shp, mem_union, mem_filter, YoungDiagram.mem_cells]

theorem strip_of {p q : YoungDiagram} (h1 : p ≤ q) (h2 : ∀ i j, (i + 1, j) ∈ q → (i, j) ∈ p) :
    strip p q := by
  intro i
  refine ⟨rl_le.1 h1 i, ?_⟩
  by_contra hc
  have := mem_iff_lt_rowLen.1 (h2 i _ (mem_iff_lt_rowLen.2 (not_le.1 hc)))
  omega

theorem strip_mem {p q : YoungDiagram} (h : strip p q) {i j : ℕ} (hq : (i + 1, j) ∈ q) : (i, j) ∈ p := by
  rw [mem_iff_lt_rowLen] at hq ⊢
  have := (h i).2
  omega

theorem rl_zero_of {mu : YoungDiagram} {n k : ℕ} (hn : mu.rowLen n = 0) (hk : n ≤ k) : mu.rowLen k = 0 := by
  have := mu.rowLen_anti _ _ hk; omega

theorem shp_mem {lam mu nu : YoungDiagram} (t : LR lam mu nu) {n : ℕ} (hn : mu.rowLen n = 0) :
    shp t ∈ LRCh n lam mu nu := by
  classical
  have hK := shp_key t
  have hent : ∀ i j, (i, j) ∈ skewCells lam nu → t.entry i j < n := by
    intro i j hij
    by_contra hc
    have h0 := t.content (t.entry i j)
    rw [rl_zero_of hn (not_lt.1 hc), Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 hij rfl
  have hCh : IsCh n lam nu (shp t) := by
    refine ⟨?_, ?_, ?_⟩
    · apply YoungDiagram.ext
      ext ⟨i, j⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, hK]
      simp
    · intro k hk
      apply YoungDiagram.ext
      ext ⟨i, j⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, hK]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact t.sub h
        · exact (mem_skew.1 h).1
      · intro h
        by_cases hl : (i, j) ∈ lam
        · exact Or.inl hl
        · have := mem_skew.2 ⟨h, hl⟩
          exact Or.inr ⟨this, lt_of_lt_of_le (hent _ _ this) hk⟩
    · intro k
      apply strip_of
      · rintro ⟨i, j⟩ h
        have h' : (i, j) ∈ shp t k := h
        have : (i, j) ∈ shp t (k + 1) := by
          rw [hK] at h' ⊢
          rcases h' with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, by omega⟩
        exact this
      · intro i j h
        rw [hK] at h ⊢
        by_cases hl : (i, j) ∈ lam
        · exact Or.inl hl
        · rcases h with h | ⟨h1, h2⟩
          · exact absurd (lam.up_left_mem (Nat.le_succ i) le_rfl h) hl
          · have h3 : (i, j) ∈ skewCells lam nu :=
              mem_skew.2 ⟨nu.up_left_mem (Nat.le_succ i) le_rfl (mem_skew.1 h1).1, hl⟩
            have := t.col_strict i (i + 1) j (Nat.lt_succ_self i) h3 h1
            exact Or.inr ⟨h3, by omega⟩
  rw [LRCh, mem_filter, mem_Ch]
  refine ⟨hCh, (key_ballot hK).1 t.ballot, ?_⟩
  intro j
  have := key_card hK j
  rw [t.content] at this
  unfold cont
  omega

theorem shp_inj {lam mu nu : YoungDiagram} {t t' : LR lam mu nu} (h : shp t = shp t') : t = t' := by
  have hent : t.entry = t'.entry := by
    funext i j
    by_cases hij : (i, j) ∈ skewCells lam nu
    · have key : ∀ k, t.entry i j < k ↔ t'.entry i j < k := by
        intro k
        have h1 := shp_key t k i j
        have h2 := shp_key t' k i j
        rw [h, h2] at h1
        simp only [(mem_skew.1 hij).2, hij, false_or, true_and] at h1
        exact h1.symm
      have h1 := key (t.entry i j + 1)
      have h2 := key (t'.entry i j + 1)
      omega
    · rw [t.zeros _ _ hij, t'.zeros _ _ hij]
  cases t
  cases t'
  simp only at hent
  subst hent
  rfl

open Classical in
theorem shp_surj {lam mu nu : YoungDiagram} {n : ℕ} (hn : mu.rowLen n = 0) {p : ℕ → YoungDiagram}
    (hp : p ∈ LRCh n lam mu nu) : ∃ t : LR lam mu nu, shp t = p := by
  rw [LRCh, mem_filter, mem_Ch] at hp
  obtain ⟨hC, hg, hct⟩ := hp
  have hmono := hC.mono
  have hex : ∀ i j, (i, j) ∈ skewCells lam nu → ∃ k, (i, j) ∈ p (k + 1) := by
    intro i j h
    exact ⟨n, by rw [hC.2.1 (n + 1) (by omega)]; exact (mem_skew.1 h).1⟩
  let f : ℕ → ℕ → ℕ := fun i j => if h : (i, j) ∈ skewCells lam nu then Nat.find (hex i j h) else 0
  have hf : ∀ i j k, (i, j) ∈ skewCells lam nu → (f i j < k ↔ (i, j) ∈ p k) := by
    intro i j k h
    have e : f i j = Nat.find (hex i j h) := by simp only [f]; rw [dif_pos h]
    rw [e]
    constructor
    · intro hk
      exact hmono (Nat.succ_le_of_lt hk) (Nat.find_spec (hex i j h))
    · intro hk
      rcases k with _ | k
      · rw [hC.1] at hk
        exact absurd hk (mem_skew.1 h).2
      · exact Nat.lt_succ_of_le (Nat.find_min' (hex i j h) hk)
  have hK : Key lam nu f p := by
    intro k i j
    constructor
    · intro h
      by_cases hl : (i, j) ∈ lam
      · exact Or.inl hl
      · have hs := mem_skew.2 ⟨hC.le_nu k h, hl⟩
        exact Or.inr ⟨hs, (hf _ _ _ hs).2 h⟩
    · rintro (h | ⟨h1, h2⟩)
      · have : (i, j) ∈ p 0 := by rw [hC.1]; exact h
        exact hmono (Nat.zero_le k) this
      · exact (hf _ _ _ h1).1 h2
  let t : LR lam mu nu :=
    { sub := by rw [← hC.1]; exact hC.le_nu 0
      entry := f
      zeros := by intro i j h; simp only [f]; rw [dif_neg h]
      row_weak := by
        intro i j₁ j₂ hj h1 h2
        have := (hf _ _ (f i j₂ + 1) h2).1 (Nat.lt_succ_self _)
        have := (hf _ _ _ h1).2 ((p _).up_left_mem le_rfl hj.le this)
        omega
      col_strict := by
        intro i₁ i₂ j hi h1 h2
        obtain ⟨i₂, rfl⟩ : ∃ i', i₂ = i' + 1 := ⟨i₂ - 1, by omega⟩
        have := (hf _ _ (f (i₂ + 1) j + 1) h2).1 (Nat.lt_succ_self _)
        have := strip_mem (hC.2.2 _) this
        exact (hf _ _ _ h1).2 ((p _).up_left_mem (by omega) le_rfl this)
      content := by
        intro k
        have h1 := key_card hK k
        by_cases hk : k < n
        · have h2 := hct ⟨k, hk⟩
          unfold cont at h2
          simp only at h2
          omega
        · rw [hC.2.1 k (by omega), hC.2.1 (k + 1) (by omega)] at h1
          rw [rl_zero_of hn (not_lt.1 hk)]
          omega
      ballot := (key_ballot hK).2 hg }
  exact ⟨t, key_unique (shp_key t) hK⟩

theorem card_LR (lam mu nu : YoungDiagram) {n : ℕ} (hn : mu.rowLen n = 0) :
    Finite (LR lam mu nu) ∧ Nat.card (LR lam mu nu) = #(LRCh n lam mu nu) := by
  let g : LR lam mu nu → LRCh n lam mu nu := fun t => ⟨shp t, shp_mem t hn⟩
  have hg : Function.Bijective g := by
    constructor
    · intro t t' h
      exact shp_inj (congrArg Subtype.val h)
    · rintro ⟨p, hp⟩
      obtain ⟨t, ht⟩ := shp_surj hn hp
      exact ⟨t, Subtype.ext ht⟩
  refine ⟨Finite.of_injective g hg.1, ?_⟩
  rw [Nat.card_eq_of_bijective g hg]
  simp

theorem LRCh_card {n : ℕ} {lam mu nu : YoungDiagram} (hn : mu.rowLen n = 0) {p : ℕ → YoungDiagram}
    (hp : p ∈ LRCh n lam mu nu) : nu.card = lam.card + mu.card := by
  classical
  rw [LRCh, mem_filter, mem_Ch] at hp
  obtain ⟨hC, hg, hct⟩ := hp
  have key : ∀ k ≤ n, (p k).card = lam.card + ps mu k := by
    intro k
    induction k with
    | zero => intro _; rw [hC.1]; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hct ⟨k, by omega⟩
      have h3 := card_mono (strip_le (hC.2.2 k))
      unfold cont at h2
      simp only at h2
      rw [ps_succ]
      omega
  have := key n le_rfl
  rw [hC.2.1 n le_rfl, ← card_eq_ps mu n (fun M hM => rl_zero_of hn hM)] at this
  exact this

theorem LRCh_bot {n : ℕ} {mu nu : YoungDiagram} (hn : mu.rowLen n = 0) {p : ℕ → YoungDiagram}
    (hp : p ∈ LRCh n ⊥ mu nu) : (∀ k i, (p k).rowLen i = if i < k then mu.rowLen i else 0) := by
  classical
  rw [LRCh, mem_filter, mem_Ch] at hp
  obtain ⟨hC, hg, hct⟩ := hp
  have hA : ∀ k i, k ≤ i → (p k).rowLen i = 0 := by
    intro k
    induction k with
    | zero => intro i _; rw [hC.1, rl_bot]
    | succ k ih =>
      intro i hi
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h1 := (hC.2.2 k i).2
      have h2 := ih i (by omega)
      omega
  have hB : ∀ k i, i ≤ k → ps (p (k + 1)) i = ps (p k) i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      simp
    | succ k ih =>
      intro i hi
      rcases i with _ | i
      · simp
      · have h1 := hg k i
        unfold Badp Bad at h1
        have h2 := ih i (by omega)
        have h3 := ps_mono (strip_le (hC.2.2 (k + 1))) (i + 1)
        rw [show k + 1 + 1 = k + 2 from rfl] at *
        omega
  have hcard : ∀ k, (p k).card = ps (p k) k := fun k => card_eq_ps _ _ (fun M hM => hA k M hM)
  have hdiag : ∀ k, (p (k + 1)).rowLen k = mu.rowLen k := by
    intro k
    have h1 := hcard (k + 1)
    rw [ps_succ, hB k k le_rfl, ← hcard k] at h1
    by_cases hk : k < n
    · have h2 := hct ⟨k, hk⟩
      unfold cont at h2
      simp only at h2
      omega
    · rw [rl_zero_of hn (not_lt.1 hk)]
      rw [hC.2.1 k (by omega), hC.2.1 (k + 1) (by omega)] at h1
      rw [hC.2.1 (k + 1) (by omega)]
      omega
  have hrow : ∀ k i, i < k → (p k).rowLen i = mu.rowLen i := by
    intro k i hik
    induction k, hik using Nat.le_induction with
    | base => exact hdiag i
    | succ k hk ih =>
      have h1 := hB k (i + 1) hk
      have h2 := hB k i (by omega)
      rw [ps_succ, ps_succ] at h1
      omega
  intro k i
  split_ifs with h
  · exact hrow k i h
  · exact hA k i (not_lt.1 h)

open Classical in
theorem card_LRCh_bot {n : ℕ} {mu nu : YoungDiagram} (hn : mu.rowLen n = 0) :
    #(LRCh n ⊥ mu nu) = if mu = nu then 1 else 0 := by
  split_ifs with h
  · subst h
    have hr : ∀ k i, (toYD (fun i => if i < k then mu.rowLen i else 0)).rowLen i =
        if i < k then mu.rowLen i else 0 := by
      intro k i
      refine rowLen_toYD _ ?_ k (by simp) i
      intro i
      have := rl_anti mu i
      by_cases h1 : i + 1 < k
      · rw [if_pos h1, if_pos (by omega)]; exact this
      · rw [if_neg h1]; exact Nat.zero_le _
    have hps : ∀ k i, ps (toYD (fun i => if i < k then mu.rowLen i else 0)) i = ps mu (min i k) := by
      intro k i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [ps_succ, ih, hr]
        split_ifs with h
        · rw [min_eq_left (by omega), min_eq_left (by omega), ps_succ]
        · rw [min_eq_right (by omega), min_eq_right (by omega), add_zero]
    have hcard : ∀ k, (toYD (fun i => if i < k then mu.rowLen i else 0)).card = ps mu k := by
      intro k
      rw [card_eq_ps _ k (fun M hM => by rw [hr, if_neg (by omega)]), hps, min_self]
    rw [Finset.card_eq_one]
    refine ⟨fun k => toYD (fun i => if i < k then mu.rowLen i else 0), ?_⟩
    ext p
    rw [mem_singleton]
    constructor
    · intro hp
      funext k
      apply rl_ext
      intro i
      rw [hr, LRCh_bot hn hp]
    · rintro rfl
      rw [LRCh, mem_filter, mem_Ch]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · apply rl_ext; intro i; rw [hr, rl_bot, if_neg (by omega)]
      · intro k hk
        apply rl_ext; intro i; rw [hr]
        split_ifs with h
        · rfl
        · exact (rl_zero_of hn (by omega)).symm
      · intro k i
        rw [hr, hr, hr]
        have := rl_anti mu i
        by_cases h1 : i < k
        · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]; exact ⟨le_rfl, this⟩
        · rw [if_neg h1, if_neg (by omega : ¬ i + 1 < k + 1)]; exact ⟨Nat.zero_le _, le_rfl⟩
      · intro k i
        unfold Badp Bad
        rw [hps, hps, hps, hps]
        by_cases h1 : i ≤ k
        · rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega)]
          exact lt_irrefl _
        · rw [min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega)]
          have e1 := ps_succ mu k
          have e2 := ps_succ mu (k + 1)
          rw [show k + 1 + 1 = k + 2 from rfl] at e2
          have := rl_anti mu k
          omega
      · intro j
        unfold cont
        rw [hcard, hcard, ps_succ]
        omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    apply h
    have h1 := LRCh_bot hn hp
    rw [LRCh, mem_filter, mem_Ch] at hp
    apply rl_ext
    intro i
    have := h1 (n + i + 1) i
    rw [hp.1.2.1 _ (by omega), if_pos (by omega)] at this
    exact this.symm

end LRB

namespace LRB
open OMA.S_mo_87328_c2

theorem sigma_card {α : Type} {β : α → Type} (s : Finset α) (h : ∀ a, a ∉ s → IsEmpty (β a))
    [∀ a, Finite (β a)] : Finite (Σ a, β a) ∧ Nat.card (Σ a, β a) = ∑ a ∈ s, Nat.card (β a) := by
  have eqv : (Σ a, β a) ≃ Σ a : s, β a.1 :=
    { toFun := fun x => ⟨⟨x.1, by by_contra hc; exact (h _ hc).false x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  refine ⟨Finite.of_equiv _ eqv.symm, ?_⟩
  rw [Nat.card_congr eqv, Nat.card_sigma, Finset.sum_coe_sort s (fun a => Nat.card (β a))]

theorem exists_n (mu : YoungDiagram) : ∃ n, mu.rowLen n = 0 := by
  obtain ⟨n, hn⟩ := rl_zero mu
  exact ⟨n, hn n le_rfl⟩

instance LR_finite (lam mu nu : YoungDiagram) : Finite (LR lam mu nu) := by
  obtain ⟨n, hn⟩ := exists_n mu
  exact (card_LR lam mu nu hn).1

theorem LR_card {lam mu nu : YoungDiagram} (t : LR lam mu nu) : nu.card = lam.card + mu.card := by
  obtain ⟨n, hn⟩ := exists_n mu
  exact LRCh_card hn (shp_mem t hn)

theorem final (kap lam mu nu : YoungDiagram) :
    Finite (ProductSide kap lam mu nu) ∧ Finite (CoproductSide kap lam mu nu) ∧
      Nonempty (ProductSide kap lam mu nu ≃ CoproductSide kap lam mu nu) := by
  classical
  let N := kap.card + lam.card + mu.card + nu.card
  have hL := sigma_card (β := fun rho => LR kap lam rho × LR mu nu rho) (BB N) (by
    intro rho h
    refine ⟨fun x => h (mem_BB.2 ?_)⟩
    have := LR_card x.1
    omega)
  have hR := sigma_card (β := fun s : YoungDiagram × YoungDiagram × YoungDiagram × YoungDiagram =>
      LR s.1 s.2.1 kap × LR s.2.2.1 s.2.2.2 lam × LR s.1 s.2.2.1 mu × LR s.2.1 s.2.2.2 nu)
    (BB N ×ˢ BB N ×ˢ BB N ×ˢ BB N) (by
    rintro ⟨s1, s2, s3, s4⟩ h
    refine ⟨fun x => h ?_⟩
    have h1 := LR_card x.1
    have h2 := LR_card x.2.1
    simp only at h1 h2
    simp only [mem_product, mem_BB]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
  refine ⟨hL.1, hR.1, ?_⟩
  haveI := hL.1
  haveI := hR.1
  rw [← Finite.card_eq, hL.2, hR.2]
  simp only [Nat.card_prod]
  apply alg_main (fun l m n => Nat.card (LR l m n))
  · intro mu
    obtain ⟨n, hn⟩ := exists_n mu
    obtain ⟨X, hX, hX'⟩ := LR_op n mu
    refine ⟨X, hX, fun l m => ?_⟩
    rw [hX', (card_LR l mu m hn).2]
  · intro mu nu
    obtain ⟨n, hn⟩ := exists_n mu
    rw [(card_LR ⊥ mu nu hn).2, card_LRCh_bot hn]
  · intro l m
    obtain ⟨n, hn⟩ := exists_n m
    by_cases hl : l = ⊥
    · subst hl
      rw [(card_LR ⊥ m ⊥ hn).2, card_LRCh_bot hn]
      simp
    · rw [if_neg (fun h => hl h.1), Nat.card_eq_zero]
      left
      refine ⟨fun t => hl ?_⟩
      have := LR_card t
      rw [card_bot'] at this
      exact eq_bot_of_card (by omega)
  · intro l m n h
    have := (Nat.card_ne_zero.1 h).1
    obtain ⟨t⟩ := this
    exact LR_card t
  · omega

end LRB

theorem OMA.solution : type_of% @OMA.S_mo_87328_c2.main := by
  intro kap lam mu nu
  exact LRB.final kap lam mu nu
