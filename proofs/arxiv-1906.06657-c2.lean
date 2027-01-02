import OMAStatements.S_arxiv_1906_06657_c2
import Mathlib

/-!
Proof of arxiv-1906.06657-c2. Source of the argument: Z. Furedi and D. Gerbner, Hypergraphs without exponents,
https://arxiv.org/abs/1906.06657 (the case k = 5: Frankl and Furedi, 1987).

Upper bound. Colour the vertices with k colours and keep the transversal edges, as k-tuples x. Let D(x) be the set of
coordinates which can be changed alone so as to get another edge. As there is no Q_k(3), D(x) has at most 2 elements, so
some three coordinates avoid D(x) because k ≥ 5. Fixing the other k - 3 coordinates gives a set of triples with
edge-disjoint triangles and no accidental triangle, hence o(n ^ 2) triples by the triangle removal lemma (Ruzsa and
Szemeredi). Sum over the fixed coordinates, over the triples of coordinates, and average over the colourings.

Lower bound. A variant of the construction of the paper, with the sphere of Behrend used directly: the vertices of each of
the k parts are integer vectors of a box in dimension d, and the edges are the tuples with constant sum whose weighted
sum ∑ j x_j lies on a fixed sphere. A copy of Q_k(3) would give three distinct collinear points on the sphere. With d
large in terms of c the number of edges exceeds n ^ (k - 1 - c).
-/

open OMA.S_arxiv_1906_06657_c2

namespace HWE

/-! ### The edges of `Q_k(3)` -/

lemma mem_QEdge_inl (k r : ℕ) (i : Fin r) (a : Fin (k - r)) : (Sum.inl a : QVert k r) ∈ QEdge k r i := by
  simp [QEdge]

lemma mem_QEdge_b (k r : ℕ) (i b : Fin r) : (Sum.inr (Sum.inl b) : QVert k r) ∈ QEdge k r i ↔ b ≠ i := by
  simp [QEdge]

lemma mem_QEdge_c (k r : ℕ) (i c : Fin r) : (Sum.inr (Sum.inr c) : QVert k r) ∈ QEdge k r i ↔ c = i := by
  simp [QEdge]

lemma sum_QEdge {N : Type*} [AddCommGroup N] (k r : ℕ) (i : Fin r) (h : QVert k r → N) :
    ∑ w ∈ QEdge k r i, h w = ∑ a, h (Sum.inl a) + ∑ b, h (Sum.inr (Sum.inl b))
      - h (Sum.inr (Sum.inl i)) + h (Sum.inr (Sum.inr i)) := by
  unfold QEdge
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_singleton,
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  · abel
  · intro a _ b _ hab; simpa using hab
  · intro a _ b _ hab; simpa using hab
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, hb⟩ := hx'; simp at hb
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx hx'
    subst hx'; rcases hx with ⟨a, _, hb⟩ | ⟨b, _, hb⟩ <;> simp at hb

lemma card_QEdge (k r : ℕ) (hr : r ≤ k) (i : Fin r) : (QEdge k r i).card = k := by
  have h := sum_QEdge k r i (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have : ((QEdge k r i).card : ℤ) = k := by
    rw [h]; push_cast [Nat.cast_sub hr]; ring
  exact_mod_cast this

/-! ### Upper bound -/

open Finset SimpleGraph TripartiteFromTriangles in
/-- The theorem of Ruzsa and Szemeredi, from the triangle removal lemma. -/
lemma rs (ε : ℝ) (hε : 0 < ε) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ t : Finset (Fin n × Fin n × Fin n),
    ExplicitDisjoint t → NoAccidental t → (#t : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  have hb : 0 < triangleRemovalBound (ε / 9) := triangleRemovalBound_pos (by positivity)
  set B := triangleRemovalBound (ε / 9) with hB
  obtain ⟨n0, hn0⟩ := exists_nat_gt (B * 27)⁻¹
  refine ⟨n0 + 1, fun n hn t h1 h2 => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfar : (graph t).FarFromTriangleFree (ε / 9) := by
    refine farFromTriangleFree _ ?_
    simp only [Fintype.card_fin]; push_cast; nlinarith
  have h3 := hfar.le_card_cliqueFinset
  rw [card_triangles, ← hB] at h3
  have h4 : #t ≤ n ^ 2 := by
    have : #t ≤ #(univ : Finset (Fin n × Fin n)) := by
      refine card_le_card_of_injOn (fun x => (x.1, x.2.1)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
      rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' hh
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      have := h1.inj₂ (mem_coe.1 h) (mem_coe.1 h')
      simp [this]
    simpa [sq] using this
  have h4' : (#t : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h4
  have h5 : B * (n + n + n) ^ 3 ≤ (n : ℝ) ^ 2 := by
    refine le_trans (le_of_eq ?_) (h3.trans h4')
    simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have h6 : (B * 27 * n) * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by nlinarith
  have h7 : B * 27 * n ≤ 1 := le_of_mul_le_mul_right h6 (by positivity)
  have h8 : (B * 27)⁻¹ < n := hn0.trans_le (by exact_mod_cast (by omega : n0 ≤ n))
  rw [inv_lt_iff_one_lt_mul₀' (by positivity)] at h8
  linarith

/-- Overwrite three coordinates. -/
def upd {k n : ℕ} (i j l : Fin k) (z : Fin k → Fin n) (p : Fin n × Fin n × Fin n) : Fin k → Fin n :=
  fun m => if m = i then p.1 else if m = j then p.2.1 else if m = l then p.2.2 else z m

open Finset SimpleGraph TripartiteFromTriangles in
lemma slice {k n : ℕ} (ε : ℝ) (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hrs : ∀ t : Finset (Fin n × Fin n × Fin n),
      ExplicitDisjoint t → NoAccidental t → (#t : ℝ) ≤ ε * (n : ℝ) ^ 2)
    (E : Finset (Fin k → Fin n))
    (hi : ∀ x ∈ E, ∀ y, Function.update x i y ∈ E → y = x i)
    (hj : ∀ x ∈ E, ∀ y, Function.update x j y ∈ E → y = x j)
    (hl : ∀ x ∈ E, ∀ y, Function.update x l y ∈ E → y = x l)
    (hq : ∀ x a b c, Function.update x i a ∈ E → Function.update x j b ∈ E →
      Function.update x l c ∈ E → x i = a ∨ x j = b ∨ x l = c) :
    (#E : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ k * (ε * (n : ℝ) ^ 2) := by
  classical
  have ei : ∀ (z : Fin k → Fin n) (a b c a' : Fin n),
      upd i j l z (a', b, c) = Function.update (upd i j l z (a, b, c)) i a' := by
    intro z a b c a'; funext m; by_cases h : m = i
    · subst h; simp [upd]
    · simp [upd, h]
  have ej : ∀ (z : Fin k → Fin n) (a b c b' : Fin n),
      upd i j l z (a, b', c) = Function.update (upd i j l z (a, b, c)) j b' := by
    intro z a b c a'; funext m; by_cases h : m = j
    · subst h; simp [upd, hij.symm]
    · simp [upd, h]
  have el : ∀ (z : Fin k → Fin n) (a b c c' : Fin n),
      upd i j l z (a, b, c') = Function.update (upd i j l z (a, b, c)) l c' := by
    intro z a b c a'; funext m; by_cases h : m = l
    · subst h; simp [upd, hil.symm, hjl.symm]
    · simp [upd, h]
  have vi : ∀ (z : Fin k → Fin n) (a b c : Fin n), upd i j l z (a, b, c) i = a := by
    intro z a b c; simp [upd]
  have vj : ∀ (z : Fin k → Fin n) (a b c : Fin n), upd i j l z (a, b, c) j = b := by
    intro z a b c; simp [upd, hij.symm]
  have vl : ∀ (z : Fin k → Fin n) (a b c : Fin n), upd i j l z (a, b, c) l = c := by
    intro z a b c; simp [upd, hil.symm, hjl.symm]
  let T : (Fin k → Fin n) → Finset (Fin n × Fin n × Fin n) := fun z => univ.filter fun p => upd i j l z p ∈ E
  have hT : ∀ z, (#(T z) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    intro z
    refine hrs _ ⟨?_, ?_, ?_⟩ ⟨?_⟩
    · intro a b c a' h h'
      simp only [T, mem_filter, mem_univ, true_and] at h h'
      rw [ei z a b c a'] at h'
      have := hi _ h _ h'
      rw [vi] at this; exact this.symm
    · intro a b c a' h h'
      simp only [T, mem_filter, mem_univ, true_and] at h h'
      rw [ej z a b c a'] at h'
      have := hj _ h _ h'
      rw [vj] at this; exact this.symm
    · intro a b c a' h h'
      simp only [T, mem_filter, mem_univ, true_and] at h h'
      rw [el z a b c a'] at h'
      have := hl _ h _ h'
      rw [vl] at this; exact this.symm
    · intro a a' b b' c c' h1 h2 h3
      simp only [T, mem_filter, mem_univ, true_and] at h1 h2 h3
      rw [ei z a b c a'] at h1
      rw [ej z a b c b'] at h2
      rw [el z a b c c'] at h3
      have := hq _ _ _ _ h1 h2 h3
      rwa [vi, vj, vl] at this
  have back : ∀ (x : Fin k → Fin n) (p : Fin n × Fin n × Fin n),
      upd i j l (upd i j l x p) (x i, x j, x l) = x := by
    intro x p; funext m
    unfold upd
    split_ifs with h1 h2 h3
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rfl
  have hcard : #E * n ^ 3 ≤ ∑ z, #(T z) := by
    rw [← card_sigma]
    have h0 : #(E ×ˢ (univ : Finset (Fin n × Fin n × Fin n))) = #E * n ^ 3 := by
      rw [card_product]; simp [pow_succ, mul_assoc]
    rw [← h0]
    refine card_le_card_of_injOn (fun q => ⟨upd i j l q.1 q.2, (q.1 i, q.1 j, q.1 l)⟩) ?_ ?_
    · rintro ⟨x, p⟩ hx
      have hx' : x ∈ E := (mem_product.1 (mem_coe.1 hx)).1
      simp only [T, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, mem_filter, true_and]
      rw [back]; exact hx'
    · rintro ⟨x, p⟩ _ ⟨x', p'⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hx : x = x' := by
        rw [← back x p, ← back x' p', h1, h2, h3, h4]
      subst hx
      obtain ⟨a, b, c⟩ := p
      obtain ⟨a', b', c'⟩ := p'
      have e1 := congrFun h1 i
      have e2 := congrFun h1 j
      have e3 := congrFun h1 l
      rw [vi, vi] at e1
      rw [vj, vj] at e2
      rw [vl, vl] at e3
      simp [e1, e2, e3]
  have h1 : (#E : ℝ) * (n : ℝ) ^ 3 ≤ ∑ z, (#(T z) : ℝ) := by exact_mod_cast hcard
  refine h1.trans ((sum_le_sum fun z _ => hT z).trans (le_of_eq ?_))
  simp

open Finset in
/-- The transversal tuples of the hypergraph `H` for a colouring. -/
def Etup {k n : ℕ} (H : Finset (Finset (Fin n))) (χ : Fin n → Fin k) : Finset (Fin k → Fin n) :=
  univ.filter fun x => (∀ i, χ (x i) = i) ∧ univ.image x ∈ H

open Finset in
lemma noQ {k n : ℕ} (hk : 3 ≤ k) (H : Finset (Finset (Fin n))) (hH : ¬ ContainsCopy (Q k 3) H)
    (χ : Fin n → Fin k) (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (x : Fin k → Fin n) (a b c : Fin n) (h1 : Function.update x i a ∈ Etup H χ)
    (h2 : Function.update x j b ∈ Etup H χ) (h3 : Function.update x l c ∈ Etup H χ) :
    x i = a ∨ x j = b ∨ x l = c := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨na, nb, nc⟩ := hcon
  apply hH
  simp only [Etup, mem_filter, mem_univ, true_and] at h1 h2 h3
  have hx : ∀ m, χ (x m) = m := by
    intro m
    by_cases hm : m = i
    · have := h2.1 m
      rwa [Function.update_of_ne (by rw [hm]; exact hij)] at this
    · have := h1.1 m
      rwa [Function.update_of_ne hm] at this
  let s : Fin 3 → Fin k := ![i, j, l]
  let y : Fin 3 → Fin n := ![a, b, c]
  have hs : Function.Injective s := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [s]
  have hup : ∀ u : Fin 3, (∀ m, χ (Function.update x (s u) (y u) m) = m) ∧
      univ.image (Function.update x (s u) (y u)) ∈ H := by
    intro u; fin_cases u
    · exact h1
    · exact h2
    · exact h3
  have hy : ∀ u, χ (y u) = s u := by
    intro u; have := (hup u).1 (s u); rwa [Function.update_self] at this
  have hne : ∀ u, x (s u) ≠ y u := by
    intro u; fin_cases u
    · exact na
    · exact nb
    · exact nc
  have hcomp : #(univ \ univ.image s) = k - 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hs]; simp
  let f : Fin (k - 3) → Fin k := fun a => (univ \ univ.image s).orderEmbOfFin hcomp a
  have hf : Function.Injective f := fun a b h => by
    exact ((univ \ univ.image s).orderEmbOfFin hcomp).injective h
  have hfs : ∀ a u, f a ≠ s u := by
    intro a u h
    have h0 : f a ∈ univ \ univ.image s := orderEmbOfFin_mem _ hcomp a
    rw [h] at h0
    simp at h0
  let g : QVert k 3 → Fin n := Sum.elim (fun a => x (f a)) (Sum.elim (fun b => x (s b)) y)
  have hxinj : Function.Injective x := fun u v h => by rw [← hx u, ← hx v, h]
  have hg : Function.Injective g := by
    rintro (u | u | u) (v | v | v) h <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · rw [hf (hxinj h)]
    · exact absurd (hxinj h) (hfs _ _)
    · have := congrArg χ h
      rw [hx, hy] at this; exact absurd this (hfs _ _)
    · exact absurd (hxinj h).symm (hfs _ _)
    · rw [hs (hxinj h)]
    · have := congrArg χ h
      rw [hx, hy] at this; rw [hs this] at h; exact absurd h (hne _)
    · have := congrArg χ h
      rw [hx, hy] at this; exact absurd this.symm (hfs _ _)
    · have := congrArg χ h
      rw [hx, hy] at this; rw [hs this] at h; exact absurd h.symm (hne _)
    · have := congrArg χ h
      rw [hy, hy] at this; rw [hs this]
  refine ⟨⟨g, hg⟩, ?_⟩
  intro e he
  simp only [Q, mem_image, mem_univ, true_and] at he
  obtain ⟨u, rfl⟩ := he
  have : (QEdge k 3 u).map ⟨g, hg⟩ = univ.image (Function.update x (s u) (y u)) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rw [mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rw [mem_image]
      rcases w with w | w | w
      · exact ⟨f w, mem_univ _, by simp [g, Function.update_of_ne (hfs w u)]⟩
      · rw [mem_QEdge_b] at hw
        exact ⟨s w, mem_univ _, by simp [g, Function.update_of_ne (hs.ne hw)]⟩
      · rw [mem_QEdge_c] at hw
        subst hw
        exact ⟨s w, mem_univ _, by simp [g]⟩
    · rw [card_map, card_QEdge k 3 hk]
      exact card_image_le.trans (by simp)
  rw [this]
  exact (hup u).2

open Finset SimpleGraph TripartiteFromTriangles in
lemma colored {k n : ℕ} (hk : 5 ≤ k) (ε : ℝ)
    (hrs : ∀ t : Finset (Fin n × Fin n × Fin n),
      ExplicitDisjoint t → NoAccidental t → (#t : ℝ) ≤ ε * (n : ℝ) ^ 2)
    (H : Finset (Finset (Fin n))) (hH : ¬ ContainsCopy (Q k 3) H) (χ : Fin n → Fin k) :
    (#(Etup H χ) : ℝ) * (n : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 * ((n : ℝ) ^ k * (ε * (n : ℝ) ^ 2)) := by
  classical
  have hpos : 0 ≤ ε * (n : ℝ) ^ 2 := by
    have := hrs ∅ ⟨by simp, by simp, by simp⟩ ⟨by simp⟩
    simpa using this
  let D : (Fin k → Fin n) → Finset (Fin k) := fun x =>
    univ.filter fun m => ∃ y, y ≠ x m ∧ Function.update x m y ∈ Etup H χ
  have hD : ∀ x, #(D x) ≤ 2 := by
    intro x
    by_contra hcon
    rw [not_le, two_lt_card] at hcon
    obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := hcon
    simp only [D, mem_filter, mem_univ, true_and] at hi hj hl
    obtain ⟨a, ha, ha'⟩ := hi
    obtain ⟨b, hb, hb'⟩ := hj
    obtain ⟨c, hc, hc'⟩ := hl
    rcases noQ (by omega) H hH χ i j l hij hil hjl x a b c ha' hb' hc' with h | h | h
    · exact ha h.symm
    · exact hb h.symm
    · exact hc h.symm
  let F : Fin k × Fin k × Fin k → Finset (Fin k → Fin n) := fun p =>
    (Etup H χ).filter fun x => (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) ∧
      p.1 ∉ D x ∧ p.2.1 ∉ D x ∧ p.2.2 ∉ D x
  have hcov : Etup H χ ⊆ univ.biUnion F := by
    intro x hx
    have h1 : 2 < #(univ \ D x) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := hD x; omega
    rw [two_lt_card] at h1
    obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := h1
    rw [mem_biUnion]
    refine ⟨(i, j, l), mem_univ _, ?_⟩
    simp only [mem_sdiff, mem_univ, true_and] at hi hj hl
    exact mem_filter.2 ⟨hx, ⟨hij, hil, hjl⟩, hi, hj, hl⟩
  have hF : ∀ p, (#(F p) : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ k * (ε * (n : ℝ) ^ 2) := by
    rintro ⟨i, j, l⟩
    by_cases hd : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · obtain ⟨hij, hil, hjl⟩ := hd
      have key : ∀ m, (∀ x ∈ F (i, j, l), m ∉ D x) →
          ∀ x ∈ F (i, j, l), ∀ y, Function.update x m y ∈ F (i, j, l) → y = x m := by
        intro m hm x hx y hy
        by_contra hne
        exact hm x hx (mem_filter.2 ⟨mem_univ _, y, hne, (mem_filter.1 hy).1⟩)
      refine slice ε i j l hij hil hjl hrs (F (i, j, l)) (key i ?_) (key j ?_) (key l ?_) ?_
      · intro x hx; exact (mem_filter.1 hx).2.2.1
      · intro x hx; exact (mem_filter.1 hx).2.2.2.1
      · intro x hx; exact (mem_filter.1 hx).2.2.2.2
      · intro x a b c h1 h2 h3
        exact noQ (by omega) H hH χ i j l hij hil hjl x a b c (mem_filter.1 h1).1 (mem_filter.1 h2).1
          (mem_filter.1 h3).1
    · have : F (i, j, l) = ∅ := by
        apply filter_eq_empty_iff.2
        intro x _ h; exact hd h.1
      rw [this]; simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
  have h1 : (#(Etup H χ) : ℝ) ≤ ∑ p, (#(F p) : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  calc (#(Etup H χ) : ℝ) * (n : ℝ) ^ 3 ≤ (∑ p, (#(F p) : ℝ)) * (n : ℝ) ^ 3 := by gcongr
    _ = ∑ p, (#(F p) : ℝ) * (n : ℝ) ^ 3 := by rw [sum_mul]
    _ ≤ ∑ p : Fin k × Fin k × Fin k, (n : ℝ) ^ k * (ε * (n : ℝ) ^ 2) := sum_le_sum fun p _ => hF p
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring

open Finset in
lemma rainbow_count {k n : ℕ} (e : Finset (Fin n)) (he : #e = k) :
    k ^ n ≤ k ^ k * #(univ.filter fun χ : Fin n → Fin k => Set.InjOn χ e) := by
  classical
  let τ : e ≃ Fin k := e.equivFinOfCardEq he
  have h0 : #((univ : Finset (Fin k → Fin k)) ×ˢ (univ.filter fun χ : Fin n → Fin k => Set.InjOn χ e))
      = k ^ k * #(univ.filter fun χ : Fin n → Fin k => Set.InjOn χ e) := by
    rw [card_product]; simp
  have h1 : #(univ : Finset (Fin n → Fin k)) = k ^ n := by simp
  rw [← h0, ← h1]
  refine card_le_card_of_injOn (fun χ => (fun m => χ (τ.symm m),
    fun v => if h : v ∈ e then τ ⟨v, h⟩ else χ v)) ?_ ?_
  · intro χ _
    simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, mem_filter, true_and]
    intro u hu v hv huv
    have hu' : u ∈ e := hu
    have hv' : v ∈ e := hv
    simp only [hu', hv', dif_pos] at huv
    have := τ.injective huv
    simpa using this
  · intro χ _ χ' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    funext v
    by_cases hv : v ∈ e
    · have := congrFun h1 (τ ⟨v, hv⟩)
      simpa using this
    · have := congrFun h2 v
      simpa [hv] using this

open Finset in
lemma rainbow_le {k n : ℕ} (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, #e = k) (χ : Fin n → Fin k) :
    #(H.filter fun e : Finset (Fin n) => Set.InjOn χ (e : Set (Fin n))) ≤ #(Etup H χ) := by
  classical
  refine card_le_card_of_surjOn (fun x => univ.image x) ?_
  intro e he
  rw [mem_coe, mem_filter] at he
  obtain ⟨heH, hinj⟩ := he
  have himg : e.image χ = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, hH e heH]; simp
  have : ∀ i, ∃ v ∈ e, χ v = i := by
    intro i
    have : i ∈ e.image χ := by rw [himg]; exact mem_univ _
    simpa using this
  choose x hx hx' using this
  have hxinj : Function.Injective x := fun u v h => by rw [← hx' u, ← hx' v, h]
  have hxe : univ.image x = e := by
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_image, mem_univ, true_and] at hv
      obtain ⟨i, rfl⟩ := hv; exact hx i
    · rw [card_image_of_injective _ hxinj, hH e heH]; simp
  refine ⟨x, ?_, hxe⟩
  rw [mem_coe]
  exact mem_filter.2 ⟨mem_univ _, hx', by rw [hxe]; exact heH⟩

open Finset SimpleGraph TripartiteFromTriangles in
lemma upper_H {k n : ℕ} (hk : 5 ≤ k) (hn : 0 < n) (ε : ℝ)
    (hrs : ∀ t : Finset (Fin n × Fin n × Fin n),
      ExplicitDisjoint t → NoAccidental t → (#t : ℝ) ≤ ε * (n : ℝ) ^ 2)
    (H : Finset (Finset (Fin n))) (hH : ¬ ContainsCopy (Q k 3) H) (hu : ∀ e ∈ H, #e = k) :
    (#H : ℝ) ≤ (k : ℝ) ^ (k + 3) * ε * (n : ℝ) ^ (k - 1) := by
  classical
  have h1 : #H * k ^ n ≤ k ^ k * ∑ χ : Fin n → Fin k, #(Etup H χ) := by
    calc #H * k ^ n = ∑ e ∈ H, k ^ n := by simp
      _ ≤ ∑ e ∈ H, k ^ k * #(univ.filter fun χ : Fin n → Fin k => Set.InjOn χ e) :=
          sum_le_sum fun e he => rainbow_count e (hu e he)
      _ = k ^ k * ∑ e ∈ H, #(univ.filter fun χ : Fin n → Fin k => Set.InjOn χ e) := by rw [mul_sum]
      _ = k ^ k * ∑ χ : Fin n → Fin k, #(H.filter fun e : Finset (Fin n) => Set.InjOn χ (e : Set (Fin n))) := by
          congr 1
          simp only [card_filter]
          rw [sum_comm]
      _ ≤ _ := by gcongr with χ; exact rainbow_le H hu χ
  have h2 : (#H : ℝ) * (k : ℝ) ^ n ≤ (k : ℝ) ^ k * ∑ χ : Fin n → Fin k, (#(Etup H χ) : ℝ) := by
    exact_mod_cast h1
  have h3 : (∑ χ : Fin n → Fin k, (#(Etup H χ) : ℝ)) * (n : ℝ) ^ 3 ≤
      (k : ℝ) ^ n * ((k : ℝ) ^ 3 * ((n : ℝ) ^ k * (ε * (n : ℝ) ^ 2))) := by
    rw [sum_mul]
    refine (sum_le_sum fun χ _ => colored hk ε hrs H hH χ).trans (le_of_eq ?_)
    simp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h4 : (#H : ℝ) * (((K + 1 : ℕ) : ℝ) ^ n * (n : ℝ) ^ 3) ≤
      (((K + 1 : ℕ) : ℝ) ^ (K + 1 + 3) * ε * (n : ℝ) ^ K) * (((K + 1 : ℕ) : ℝ) ^ n * (n : ℝ) ^ 3) := by
    calc _ = ((#H : ℝ) * ((K + 1 : ℕ) : ℝ) ^ n) * (n : ℝ) ^ 3 := by ring
      _ ≤ (((K + 1 : ℕ) : ℝ) ^ (K + 1) * ∑ χ : Fin n → Fin (K + 1), (#(Etup H χ) : ℝ)) * (n : ℝ) ^ 3 := by gcongr
      _ = ((K + 1 : ℕ) : ℝ) ^ (K + 1) * ((∑ χ : Fin n → Fin (K + 1), (#(Etup H χ) : ℝ)) * (n : ℝ) ^ 3) := by ring
      _ ≤ ((K + 1 : ℕ) : ℝ) ^ (K + 1) * (((K + 1 : ℕ) : ℝ) ^ n * (((K + 1 : ℕ) : ℝ) ^ 3 * ((n : ℝ) ^ (K + 1) * (ε * (n : ℝ) ^ 2)))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 (by positivity)

open Finset Filter Asymptotics in
lemma upper (k : ℕ) (hk : 5 ≤ k) :
    (fun n : ℕ => (ex k n (Q k 3) : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (k - 1)) := by
  classical
  rw [isLittleO_iff]
  intro c hc
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨n0, hn0⟩ := rs (c / (k : ℝ) ^ (k + 3)) (by positivity)
  filter_upwards [eventually_ge_atTop (n0 + 1)] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have key : ∀ H : Finset (Finset (Fin n)), ¬ ContainsCopy (Q k 3) H → (∀ e ∈ H, #e = k) →
      #H ≤ ⌊c * (n : ℝ) ^ (k - 1)⌋₊ := by
    intro H h1 h2
    apply Nat.le_floor
    refine (upper_H hk (by omega) _ (hn0 n (by omega)) H h1 h2).trans (le_of_eq ?_)
    field_simp
  have h2 : ex k n (Q k 3) ≤ ⌊c * (n : ℝ) ^ (k - 1)⌋₊ := by
    unfold ex
    apply Finset.sup_le
    intro H hH
    rw [mem_filter, mem_powerset] at hH
    exact key H hH.2 fun e he => (mem_powersetCard.1 (hH.1 he)).2
  exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))

end HWE

namespace HWE
/-! ### Lower bound -/

open Finset in
lemma le_ex {k n : ℕ} {W : Type} (F : Finset (Finset W)) (H : Finset (Finset (Fin n)))
    (hu : ∀ e ∈ H, #e = k) (hH : ¬ ContainsCopy F H) : #H ≤ ex k n F := by
  classical
  unfold ex
  apply Finset.le_sup (f := Finset.card)
  rw [mem_filter, mem_powerset]
  exact ⟨fun e he => mem_powersetCard.2 ⟨subset_univ _, hu e he⟩, hH⟩

lemma three_roots (p0 p1 p2 α β γ r : ℤ) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (h0 : α + 2 * p0 * β + p0 ^ 2 * γ = r) (h1 : α + 2 * p1 * β + p1 ^ 2 * γ = r)
    (h2 : α + 2 * p2 * β + p2 ^ 2 * γ = r) : γ = 0 := by
  have e1 : (p0 - p1) * (2 * β + (p0 + p1) * γ) = 0 := by linear_combination h0 - h1
  have e2 : (p0 - p2) * (2 * β + (p0 + p2) * γ) = 0 := by linear_combination h0 - h2
  have e1' := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 h01)
  have e2' := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 h02)
  have e3 : (p1 - p2) * γ = 0 := by linear_combination e1' - e2'
  exact (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 h12)

/-- The vertices of one part. -/
abbrev Box (k d M : ℕ) : Type := Fin d → Fin (k * M + 1)

open Finset in
/-- Tuples with coordinate sums `k * M` and weighted sum on the sphere of squared radius `r`. -/
def Tup (k d M r : ℕ) : Finset (Fin k → Box k d M) :=
  univ.filter fun x => (∀ t, ∑ j, (x j t : ℕ) = k * M) ∧ ∑ t, (∑ j : Fin k, (j : ℕ) * (x j t : ℕ)) ^ 2 = r

open Finset in
/-- The edge of a tuple. -/
def edg {k d M n : ℕ} (φ : Fin k × Box k d M ↪ Fin n) (x : Fin k → Box k d M) : Finset (Fin n) :=
  univ.image fun j => φ (j, x j)

open Finset in
lemma edg_card {k d M n : ℕ} (φ : Fin k × Box k d M ↪ Fin n) (x : Fin k → Box k d M) :
    #(edg φ x) = k := by
  unfold edg
  rw [card_image_of_injective]
  · simp
  · intro i j h
    exact (Prod.mk.inj (φ.injective h)).1

open Finset in
lemma edg_inj {k d M n : ℕ} (φ : Fin k × Box k d M ↪ Fin n) : Function.Injective (edg φ) := by
  intro x y h
  funext j
  have : φ (j, x j) ∈ edg φ y := by rw [← h]; exact mem_image_of_mem _ (mem_univ _)
  simp only [edg, mem_image, mem_univ, true_and] at this
  obtain ⟨i, hi⟩ := this
  have := Prod.mk.inj (φ.injective hi)
  obtain ⟨rfl, h2⟩ := this
  exact h2.symm

open Finset in
lemma free {k d M n r : ℕ} (hk : 3 ≤ k) (φ : Fin k × Box k d M ↪ Fin n) :
    ¬ ContainsCopy (Q k 3) ((Tup k d M r).image (edg φ)) := by
  classical
  rintro ⟨g, hg⟩
  have h1 : ∀ i : Fin 3, ∃ x ∈ Tup k d M r, edg φ x = (QEdge k 3 i).map g := by
    intro i
    have := hg (QEdge k 3 i) (mem_image_of_mem _ (mem_univ _))
    simpa only [mem_image] using this
  choose x hxT hx using h1
  have h2 : ∀ w : QVert k 3, ∃ i, w ∈ QEdge k 3 i := by
    rintro (w | w | w)
    · exact ⟨0, mem_QEdge_inl _ _ _ _⟩
    · refine ⟨w + 1, (mem_QEdge_b _ _ _ _).2 ?_⟩
      fin_cases w <;> decide
    · exact ⟨w, (mem_QEdge_c _ _ _ _).2 rfl⟩
  have h3 : ∀ w : QVert k 3, ∃ p, φ p = g w := by
    intro w
    obtain ⟨i, hi⟩ := h2 w
    have : g w ∈ edg φ (x i) := by rw [hx]; exact mem_map_of_mem _ hi
    simp only [edg, mem_image, mem_univ, true_and] at this
    obtain ⟨j, hj⟩ := this
    exact ⟨_, hj⟩
  choose P hP using h3
  have hPinj : Function.Injective P := fun u v h => g.injective (by rw [← hP, ← hP, h])
  have hF : ∀ i, ∀ w ∈ QEdge k 3 i, (P w).2 = x i (P w).1 := by
    intro i w hw
    have : g w ∈ edg φ (x i) := by rw [hx]; exact mem_map_of_mem _ hw
    simp only [edg, mem_image, mem_univ, true_and] at this
    obtain ⟨j, hj⟩ := this
    rw [← hP] at hj
    have := φ.injective hj
    rw [← this]
  have hinj : ∀ i, Set.InjOn (fun w => (P w).1) (QEdge k 3 i : Set (QVert k 3)) := by
    intro i u hu v hv huv
    apply hPinj
    have huv' : (P u).1 = (P v).1 := huv
    exact Prod.ext huv' (by rw [hF i u hu, hF i v hv, huv'])
  have himg : ∀ i, (QEdge k 3 i).image (fun w => (P w).1) = univ := by
    intro i
    apply eq_univ_of_card
    rw [card_image_of_injOn (hinj i), card_QEdge k 3 hk]; simp
  have hsum : ∀ i, ∀ G : Fin k → Box k d M → ℤ,
      ∑ j, G j (x i j) = ∑ w ∈ QEdge k 3 i, G (P w).1 (P w).2 := by
    intro i G
    rw [← himg i, sum_image (hinj i)]
    exact sum_congr rfl fun w hw => by rw [hF i w hw]
  let q : Fin (k - 3) ⊕ Fin 3 → Fin k :=
    Sum.elim (fun a => (P (Sum.inl a)).1) (fun b => (P (Sum.inr (Sum.inl b))).1)
  have hq : Function.Injective q := by
    have hex : ∀ u v : Fin 3, ∃ i, u ≠ i ∧ v ≠ i := by decide
    rintro (u | u) (v | v) h <;> simp only [q, Sum.elim_inl, Sum.elim_inr] at h
    · have := hinj 0 (mem_QEdge_inl _ _ _ u) (mem_QEdge_inl _ _ _ v) h
      simpa using this
    · obtain ⟨i, hi, -⟩ := hex v v
      have := hinj i (mem_QEdge_inl _ _ _ u) ((mem_QEdge_b _ _ _ v).2 hi) h
      simp at this
    · obtain ⟨i, hi, -⟩ := hex u u
      have := hinj i ((mem_QEdge_b _ _ _ u).2 hi) (mem_QEdge_inl _ _ _ v) h
      simp at this
    · obtain ⟨i, hi, hi'⟩ := hex u v
      have := hinj i ((mem_QEdge_b _ _ _ u).2 hi) ((mem_QEdge_b _ _ _ v).2 hi') h
      simpa using this
  have hqs : Function.Surjective q := by
    refine ((Fintype.bijective_iff_injective_and_card q).2 ⟨hq, ?_⟩).2
    simp; omega
  have hpc : ∀ i : Fin 3, (P (Sum.inr (Sum.inr i))).1 = (P (Sum.inr (Sum.inl i))).1 := by
    intro i
    obtain ⟨w, hw⟩ := hqs (P (Sum.inr (Sum.inr i))).1
    rcases w with w | w
    · have := hinj i (mem_QEdge_inl _ _ _ w) ((mem_QEdge_c _ _ _ i).2 rfl) hw
      simp at this
    · by_cases hwi : w = i
      · subst hwi; exact hw.symm
      · have := hinj i ((mem_QEdge_b _ _ _ w).2 hwi) ((mem_QEdge_c _ _ _ i).2 rfl) hw
        simp at this
  let p : Fin 3 → ℤ := fun i => ((P (Sum.inr (Sum.inl i))).1 : ℕ)
  have hp : ∀ i j, i ≠ j → p i ≠ p j := by
    intro i j hij h
    have h' : (P (Sum.inr (Sum.inl i))).1 = (P (Sum.inr (Sum.inl j))).1 := by
      apply Fin.ext
      simp only [p] at h
      exact_mod_cast h
    have := @hq (Sum.inr i) (Sum.inr j) h'
    exact hij (by simpa using this)
  let u : QVert k 3 → Fin d → ℤ := fun w t => (((P w).2 t : ℕ) : ℤ)
  let δ : Fin d → ℤ := fun t =>
    (k * M : ℤ) - (∑ a, u (Sum.inl a) t + ∑ b, u (Sum.inr (Sum.inl b)) t)
  have hδ : ∀ i t, u (Sum.inr (Sum.inr i)) t - u (Sum.inr (Sum.inl i)) t = δ t := by
    intro i t
    have h := (mem_filter.1 (hxT i)).2.1 t
    have h' : ∑ j, (((x i j t : ℕ)) : ℤ) = k * M := by exact_mod_cast h
    rw [hsum i (fun _ b => ((b t : ℕ) : ℤ)), sum_QEdge] at h'
    simp only [δ, u]
    linear_combination h'
  let X : Fin d → ℤ := fun t => ∑ a, (((P (Sum.inl a)).1 : ℕ) : ℤ) * u (Sum.inl a) t +
    ∑ b, (((P (Sum.inr (Sum.inl b))).1 : ℕ) : ℤ) * u (Sum.inr (Sum.inl b)) t
  have hr : ∀ i, ∑ t, (X t + p i * δ t) ^ 2 = r := by
    intro i
    have h := (mem_filter.1 (hxT i)).2.2
    have h' : ∑ t, (∑ j : Fin k, ((j : ℕ) : ℤ) * (((x i j t : ℕ)) : ℤ)) ^ 2 = r := by exact_mod_cast h
    rw [← h']
    refine sum_congr rfl fun t _ => ?_
    congr 1
    rw [hsum i (fun j b => ((j : ℕ) : ℤ) * ((b t : ℕ) : ℤ)), sum_QEdge, hpc i, ← hδ i t]
    simp only [X, u, p]
    ring
  have hexp : ∀ i, ∑ t, X t ^ 2 + 2 * p i * ∑ t, X t * δ t + p i ^ 2 * ∑ t, δ t ^ 2 = r := by
    intro i
    rw [← hr i, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hγ := three_roots (p 0) (p 1) (p 2) _ _ _ _ (hp 0 1 (by decide)) (hp 0 2 (by decide))
    (hp 1 2 (by decide)) (hexp 0) (hexp 1) (hexp 2)
  have hδ0 : ∀ t, δ t = 0 := by
    intro t
    have := (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (δ t))).1 hγ t (mem_univ t)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hlast : P (Sum.inr (Sum.inr 0)) = P (Sum.inr (Sum.inl 0)) := by
    refine Prod.ext (hpc 0) ?_
    funext t
    have h := hδ 0 t
    rw [hδ0 t] at h
    apply Fin.ext
    have : u (Sum.inr (Sum.inr 0)) t = u (Sum.inr (Sum.inl 0)) t := by linarith
    simp only [u] at this
    exact_mod_cast this
  have := hPinj hlast
  simp at this

open Finset in
lemma count {K d M : ℕ} (hM : 1 ≤ M) :
    M ^ (d * K) ≤ #(univ.filter fun x : Fin (K + 1) → Box (K + 1) d M => ∀ t, ∑ j, (x j t : ℕ) = (K + 1) * M) := by
  classical
  have h0 : #(univ : Finset (Fin K → Fin d → Fin M)) = M ^ (d * K) := by
    simp [pow_mul]
  rw [← h0]
  have hlt : ∀ (y : Fin K → Fin d → Fin M) i t, (y i t : ℕ) < (K + 1) * M + 1 := by
    intro y i t
    have := (y i t).2
    nlinarith
  have hs : ∀ (y : Fin K → Fin d → Fin M) t, ∑ i, (y i t : ℕ) ≤ (K + 1) * M := by
    intro y t
    calc ∑ i, (y i t : ℕ) ≤ ∑ i : Fin K, M := sum_le_sum fun i _ => (y i t).2.le
      _ = K * M := by simp
      _ ≤ _ := by gcongr; omega
  refine card_le_card_of_injOn (fun y => Fin.cons (fun t => ⟨(K + 1) * M - ∑ i, (y i t : ℕ), by omega⟩)
    (fun i t => ⟨y i t, hlt y i t⟩)) ?_ ?_
  · intro y _
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun t => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have := hs y t
    omega
  · intro y _ y' _ h
    funext i t
    have := congrFun (congrFun h (Fin.succ i)) t
    simp only [Fin.cons_succ, Fin.mk.injEq] at this
    exact Fin.ext this

open Finset in
lemma lower_raw {k d M n : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M) (hn : k * (k * M + 1) ^ d ≤ n) :
    M ^ (d * (k - 1)) ≤ (d * (k * (k * M)) ^ 2 + 1) * ex k n (Q k 3) := by
  classical
  obtain ⟨φ⟩ : Nonempty (Fin k × Box k d M ↪ Fin n) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hn
  have hT : ∀ r, #(Tup k d M r) ≤ ex k n (Q k 3) := by
    intro r
    rw [← card_image_of_injective _ (edg_inj φ)]
    refine le_ex _ _ ?_ (free hk φ)
    intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.1 he
    exact edg_card φ x
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine (count (K := K) (d := d) hM).trans ?_
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin (K + 1) → Box (K + 1) d M =>
    ∑ t, (∑ j : Fin (K + 1), (j : ℕ) * (x j t : ℕ)) ^ 2)
    (t := range (d * ((K + 1) * ((K + 1) * M)) ^ 2 + 1))]
  · calc _ ≤ ∑ r ∈ range (d * ((K + 1) * ((K + 1) * M)) ^ 2 + 1), ex (K + 1) n (Q (K + 1) 3) := by
          refine sum_le_sum fun r _ => ?_
          refine le_trans (le_of_eq ?_) (hT r)
          rw [filter_filter]; rfl
      _ = _ := by simp
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    rw [mem_coe, mem_range, Nat.lt_succ_iff]
    calc ∑ t, (∑ j : Fin (K + 1), (j : ℕ) * (x j t : ℕ)) ^ 2
        ≤ ∑ t : Fin d, ((K + 1) * ((K + 1) * M)) ^ 2 := by
          refine sum_le_sum fun t _ => ?_
          gcongr
          calc ∑ j : Fin (K + 1), (j : ℕ) * (x j t : ℕ) ≤ ∑ j : Fin (K + 1), (K + 1) * (x j t : ℕ) :=
                sum_le_sum fun j _ => Nat.mul_le_mul_right _ j.2.le
            _ = (K + 1) * ((K + 1) * M) := by rw [← mul_sum, hx.2 t]
      _ = _ := by simp

open Filter in
lemma lower (k : ℕ) (hk : 3 ≤ k) (c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → (n : ℝ) ^ ((k : ℝ) - 1 - c) < (ex k n (Q k 3) : ℝ) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c', hc', hc1, hcc⟩ : ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ c' ≤ c :=
    ⟨min c 1, lt_min hc one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨d, hd⟩ := exists_nat_ge (3 / c')
  have hd3 : 3 ≤ (d : ℝ) * c' := by rwa [div_le_iff₀ hc'] at hd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hd3; norm_num at hd3
    · exact h
  set s : ℝ := (k : ℝ) - 1 - c' with hs
  have hs0 : 0 ≤ s := by linarith
  set C1 : ℝ := (k : ℝ) * (3 * k) ^ d with hC1
  set C2 : ℝ := (d : ℝ) * (k * k) ^ 2 + 1 with hC2
  have hC1p : 0 < C1 := by positivity
  have hC2p : 0 < C2 := by positivity
  obtain ⟨M0, hM0⟩ := exists_nat_gt (C1 ^ s * C2)
  have hM0p : 1 ≤ M0 := by
    have : (0 : ℝ) < M0 := lt_trans (by positivity) hM0
    exact_mod_cast this
  refine ⟨k * (k * M0 + 1) ^ d, fun n hn => ?_⟩
  have hself : ∀ M : ℕ, M < k * (k * M + 1) ^ d := by
    intro M
    calc M < k * M + 1 := by nlinarith
      _ ≤ (k * M + 1) ^ d := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  let p : ℕ → Prop := fun M => k * (k * M + 1) ^ d ≤ n
  have hM0n : M0 ≤ n := ((hself M0).trans hn).le
  set M := Nat.findGreatest p n with hM
  have h1 : M0 ≤ M := Nat.le_findGreatest hM0n hn.le
  have h2 : k * (k * M + 1) ^ d ≤ n := Nat.findGreatest_spec (P := p) hM0n hn.le
  have hMn : M < n := (hself M).trans_le h2
  have h3 : n < k * (k * (M + 1) + 1) ^ d := by
    by_contra hcon
    exact Nat.findGreatest_is_greatest (P := p) (Nat.lt_succ_self M) hMn (not_lt.1 hcon)
  have hM1 : 1 ≤ M := hM0p.trans h1
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (n : ℝ) ≤ C1 * (M : ℝ) ^ (d : ℝ) := by
    have : n ≤ k * (3 * k * M) ^ d := by
      refine h3.le.trans ?_
      gcongr
      nlinarith
    have h' : (n : ℝ) ≤ k * (3 * k * M) ^ d := by exact_mod_cast this
    rw [Real.rpow_natCast, hC1]
    calc (n : ℝ) ≤ _ := h'
      _ = _ := by ring
  have h5 : (n : ℝ) ^ s ≤ C1 ^ s * (M : ℝ) ^ ((d : ℝ) * s) := by
    calc (n : ℝ) ^ s ≤ (C1 * (M : ℝ) ^ (d : ℝ)) ^ s := by gcongr
      _ = _ := by rw [Real.mul_rpow hC1p.le (by positivity), ← Real.rpow_mul (by positivity)]
  have h6 := lower_raw (d := d) hk hM1 h2
  have h6' : (M : ℝ) ^ (d * (k - 1)) ≤ ((d : ℝ) * (k * (k * M)) ^ 2 + 1) * (ex k n (Q k 3) : ℝ) := by
    exact_mod_cast h6
  have h7 : (d : ℝ) * (k * (k * M)) ^ 2 + 1 ≤ C2 * (M : ℝ) ^ 2 := by
    rw [hC2]
    have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1'
    nlinarith
  have h8 : (M : ℝ) ^ ((d : ℝ) * s) * (M : ℝ) ^ 2 * M ≤ (M : ℝ) ^ (d * (k - 1)) := by
    have e1 : (M : ℝ) ^ ((d : ℝ) * s) * (M : ℝ) ^ 2 * M = (M : ℝ) ^ ((d : ℝ) * s + 3) := by
      rw [Real.rpow_add (by positivity)]
      have : (M : ℝ) ^ (3 : ℝ) = (M : ℝ) ^ 2 * M := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [this]; ring
    have e2 : (M : ℝ) ^ (d * (k - 1)) = (M : ℝ) ^ ((d : ℝ) * ((k : ℝ) - 1)) := by
      rw [← Real.rpow_natCast]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; rfl
    rw [e1, e2]
    apply Real.rpow_le_rpow_of_exponent_le hM1'
    rw [hs]; nlinarith
  have h9 : C1 ^ s * C2 < M := hM0.trans_le (by exact_mod_cast h1)
  have hA : 0 < (M : ℝ) ^ ((d : ℝ) * s) := by positivity
  have hMp : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h10 : (n : ℝ) ^ s * (C2 * (M : ℝ) ^ 2) < (ex k n (Q k 3) : ℝ) * (C2 * (M : ℝ) ^ 2) := by
    calc (n : ℝ) ^ s * (C2 * (M : ℝ) ^ 2)
        ≤ C1 ^ s * (M : ℝ) ^ ((d : ℝ) * s) * (C2 * (M : ℝ) ^ 2) := by gcongr
      _ = (M : ℝ) ^ ((d : ℝ) * s) * (M : ℝ) ^ 2 * (C1 ^ s * C2) := by ring
      _ < (M : ℝ) ^ ((d : ℝ) * s) * (M : ℝ) ^ 2 * M := by gcongr
      _ ≤ _ := h8
      _ ≤ _ := h6'
      _ ≤ (C2 * (M : ℝ) ^ 2) * (ex k n (Q k 3) : ℝ) := by gcongr
      _ = _ := by ring
  have h11 : (n : ℝ) ^ s < (ex k n (Q k 3) : ℝ) := lt_of_mul_lt_mul_right h10 (by positivity)
  refine lt_of_le_of_lt ?_ h11
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hs]; linarith)

/-! ### No exponent -/

open Filter Asymptotics in
lemma no_exp (k : ℕ) (hk : 1 ≤ k) (f : ℕ → ℕ)
    (h1 : (fun n : ℕ => (f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (k - 1)))
    (h2 : ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → (n : ℝ) ^ ((k : ℝ) - 1 - c) < (f n : ℝ)) :
    HasNoExponent f := by
  rintro ⟨α, hα⟩
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  by_cases h : (k : ℝ) - 1 ≤ α
  · have h3 : (fun n : ℕ => (n : ℝ) ^ (k - 1)) =O[atTop] fun n : ℕ => (n : ℝ) ^ α := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
        ← Real.rpow_natCast, hcast]
      exact Real.rpow_le_rpow_of_exponent_le hn' h
    have h4 := (h3.trans hα.2).trans_isLittleO h1
    refine isLittleO_irrefl ?_ h4
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · rw [not_le] at h
    obtain ⟨n0, hn0⟩ := h2 (((k : ℝ) - 1 - α) / 2) (by linarith)
    obtain ⟨C, hC⟩ := hα.1.bound
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (((k : ℝ) - 1 - α) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn, hn1, hn2, hn3⟩ := (hC.and ((eventually_gt_atTop n0).and
      ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop C)))).exists
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn2
    have h5 := hn0 n hn1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
    have h6 : (n : ℝ) ^ ((k : ℝ) - 1 - ((k : ℝ) - 1 - α) / 2) =
        (n : ℝ) ^ (((k : ℝ) - 1 - α) / 2) * (n : ℝ) ^ α := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [h6] at h5
    have h7 : 0 < (n : ℝ) ^ α := by positivity
    have := h5.trans_le hn
    have := lt_of_mul_lt_mul_right this h7.le
    linarith

end HWE

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06657_c2.main := by
  intro k hk
  have h1 := HWE.upper k hk
  have h2 : ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      (n : ℝ) ^ ((k : ℝ) - 1 - c) < (ex k n (Q k 3) : ℝ) := fun c hc => HWE.lower k (by omega) c hc
  refine ⟨?_, h1, h2, HWE.no_exp k (by omega) _ h1 h2⟩
  intro e he
  simp only [Q, Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨i, rfl⟩ := he
  exact HWE.card_QEdge k 3 (by omega) i
