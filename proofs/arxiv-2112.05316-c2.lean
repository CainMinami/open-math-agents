import OMAStatements.S_arxiv_2112_05316_c2
import Mathlib

namespace OMA.P_arxiv_2112_05316_c2

open OMA.S_arxiv_2112_05316_c2 Finset

section general

variable {W : Type}

lemma exists_opt (G : SimpleGraph W) (m : ℕ) :
    ∃ H : SimpleGraph (W × Fin m), IsCover G m H ∧ numColorings H = dpColorFn G m := by
  have hne : (numColorings '' {H : SimpleGraph (W × Fin m) | IsCover G m H}).Nonempty :=
    ⟨_, ⟨⊥, ⟨fun _ _ _ _ h => by simp at h, fun _ _ _ _ _ h => by simp at h⟩, rfl⟩⟩
  obtain ⟨H, hH, he⟩ := Nat.sInf_mem hne
  exact ⟨H, hH, he⟩

lemma le_of_cover {G : SimpleGraph W} {m : ℕ} {H : SimpleGraph (W × Fin m)}
    (hH : IsCover G m H) : dpColorFn G m ≤ numColorings H :=
  Nat.sInf_le ⟨H, hH, rfl⟩

lemma num_mono [Finite W] {m : ℕ} {H H' : SimpleGraph (W × Fin m)} (h : H ≤ H') :
    numColorings H' ≤ numColorings H := by
  unfold numColorings
  exact Nat.card_le_card_of_injective
    (fun c => ⟨c.1, fun x y hx => c.2 x y (h hx)⟩)
    (fun a b hab => Subtype.ext (by have hv := congrArg Subtype.val hab; exact hv))

/-- Relabel every fibre by a permutation. -/
def relabel {m : ℕ} (H : SimpleGraph (W × Fin m)) (g : W → Equiv.Perm (Fin m)) :
    SimpleGraph (W × Fin m) :=
  H.comap (fun p => (p.1, g p.1 p.2))

lemma relabel_cover {G : SimpleGraph W} {m : ℕ} {H : SimpleGraph (W × Fin m)}
    (g : W → Equiv.Perm (Fin m)) (hc : IsCover G m H) : IsCover G m (relabel H g) :=
  ⟨fun x y i j h => hc.1 _ _ _ _ h,
    fun x y i j k h1 h2 => (g y).injective (hc.2 _ _ _ _ _ h1 h2)⟩

lemma relabel_num {m : ℕ} (H : SimpleGraph (W × Fin m)) (g : W → Equiv.Perm (Fin m)) :
    numColorings (relabel H g) = numColorings H := by
  unfold numColorings
  exact Nat.card_congr
    { toFun := fun c => ⟨fun x => g x (c.1 x), fun x y h => c.2 x y h⟩
      invFun := fun c => ⟨fun x => (g x).symm (c.1 x), fun x y h =>
        c.2 x y (by simpa [relabel] using h)⟩
      left_inv := fun c => by ext x; simp
      right_inv := fun c => by ext x; simp }

lemma num_eq [Fintype W] [DecidableEq W] {m : ℕ} (H : SimpleGraph (W × Fin m))
    [DecidablePred (IsDPColoring H)] :
    numColorings H = (univ.filter (IsDPColoring H)).card := by
  unfold numColorings
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Some optimal cover is a full, canonically labelled cover on the edge `uv`. -/
lemma normalize [Finite W] (G : SimpleGraph W) (m : ℕ) (u v : W) (huv : G.Adj u v) :
    ∃ H : SimpleGraph (W × Fin m), IsCover G m H ∧ numColorings H ≤ dpColorFn G m ∧
      ∀ i j : Fin m, H.Adj (u, i) (v, j) ↔ i = j := by
  classical
  obtain ⟨H0, hc, hn⟩ := exists_opt G m
  have hne : u ≠ v := huv.ne
  let f : Fin m → Fin m := fun i => if h : ∃ j, H0.Adj (u, i) (v, j) then h.choose else i
  have hf : ∀ i j, H0.Adj (u, i) (v, j) → f i = j := by
    intro i j h
    have hex : ∃ j, H0.Adj (u, i) (v, j) := ⟨j, h⟩
    simp only [f, dif_pos hex]
    exact hc.2 u v i _ _ hex.choose_spec h
  have hinj : Set.InjOn f (univ.filter fun i => ∃ j, H0.Adj (u, i) (v, j) : Finset (Fin m)) := by
    intro i hi i' hi' hii
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    obtain ⟨j, hj⟩ := hi
    obtain ⟨j', hj'⟩ := hi'
    have e1 := hf i j hj
    have e2 := hf i' j' hj'
    have hjj : j = j' := by rw [← e1, ← e2]; exact hii
    subst hjj
    exact hc.2 v u j i i' hj.symm hj'.symm
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin m)))
    (s := univ.filter fun i => ∃ j, H0.Adj (u, i) (v, j)) (f := f) (by simp)
    (Finset.subset_univ _) hinj
  let π : Equiv.Perm (Fin m) := g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hπ : ∀ i j, H0.Adj (u, i) (v, j) → π i = j := by
    intro i j h
    have hi : i ∈ (univ.filter fun i => ∃ j, H0.Adj (u, i) (v, j)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨j, h⟩
    show ((g i : Fin m)) = j
    rw [hg i hi, hf i j h]
  let E : SimpleGraph (W × Fin m) :=
    SimpleGraph.fromRel (fun p q => p.1 = u ∧ q.1 = v ∧ q.2 = π p.2)
  let H1 := H0 ⊔ E
  have hH1 : ∀ x y i j, H1.Adj (x, i) (y, j) → (x = u ∧ y = v ∧ j = π i) ∨
      (x = v ∧ y = u ∧ i = π j) ∨
      (¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u) ∧ H0.Adj (x, i) (y, j)) := by
    intro x y i j h
    rcases (SimpleGraph.sup_adj _ _ _ _).1 h with h | h
    · by_cases h1 : x = u ∧ y = v
      · obtain ⟨hx, hy⟩ := h1
        rw [hx, hy] at h
        exact Or.inl ⟨hx, hy, (hπ i j h).symm⟩
      · by_cases h2 : x = v ∧ y = u
        · obtain ⟨hx, hy⟩ := h2
          rw [hx, hy] at h
          exact Or.inr (Or.inl ⟨hx, hy, (hπ j i h.symm).symm⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, h⟩)
    · rw [SimpleGraph.fromRel_adj] at h
      rcases h.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
  have hc1 : IsCover G m H1 := by
    refine ⟨fun x y i j h => ?_, fun x y i j k h1 h2 => ?_⟩
    · rcases hH1 x y i j h with ⟨hx, hy, -⟩ | ⟨hx, hy, -⟩ | ⟨-, -, h⟩
      · rw [hx, hy]; exact huv
      · rw [hx, hy]; exact huv.symm
      · exact hc.1 _ _ _ _ h
    · rcases hH1 x y i j h1 with ⟨hx, hy, e1⟩ | ⟨hx, hy, e1⟩ | ⟨n1, n2, a1⟩ <;>
      rcases hH1 x y i k h2 with ⟨hx', hy', e2⟩ | ⟨hx', hy', e2⟩ | ⟨n1', n2', a2⟩
      · rw [e1, e2]
      · exact absurd (hx.symm.trans hx') hne
      · exact absurd ⟨hx, hy⟩ n1'
      · exact absurd (hx'.symm.trans hx) hne
      · exact π.injective (e1.symm.trans e2)
      · exact absurd ⟨hx, hy⟩ n2'
      · exact absurd ⟨hx', hy'⟩ n1
      · exact absurd ⟨hx', hy'⟩ n2
      · exact hc.2 _ _ _ _ _ a1 a2
  have hn1 : numColorings H1 ≤ dpColorFn G m := by
    rw [← hn]; exact num_mono le_sup_left
  let g' : W → Equiv.Perm (Fin m) := fun x => if x = v then π else 1
  refine ⟨relabel H1 g', relabel_cover g' hc1, by rw [relabel_num]; exact hn1, ?_⟩
  intro i j
  have gu : g' u = 1 := if_neg hne
  have gv : g' v = π := if_pos rfl
  show H1.Adj (u, g' u i) (v, g' v j) ↔ i = j
  rw [gu, gv, Equiv.Perm.one_apply]
  constructor
  · intro h
    rcases hH1 u v i (π j) h with ⟨-, -, e⟩ | ⟨e1, -, -⟩ | ⟨n, -, -⟩
    · exact (π.injective e).symm
    · exact absurd e1 hne
    · exact absurd ⟨rfl, rfl⟩ n
  · rintro rfl
    refine (SimpleGraph.sup_adj _ _ _ _).2 (Or.inr ?_)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => hne (congrArg Prod.fst h), Or.inl ⟨rfl, rfl, rfl⟩⟩

end general

lemma exists_perm_pair {m : ℕ} (a b c d : Fin m) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm (Fin m), τ a = c ∧ τ b = d := by
  refine ⟨Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c, ?_, ?_⟩
  · have h1 : Equiv.swap a c a = c := Equiv.swap_apply_left a c
    have h2 : c ≠ Equiv.swap a c b := by
      intro h
      apply hab
      apply (Equiv.swap a c).injective
      rw [h1]
      exact h
    rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne h2 hcd]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Permutations sending `a ↦ c` and `b ↦ d`. -/
def fib {m : ℕ} (a b c d : Fin m) : Finset (Equiv.Perm (Fin m)) :=
  univ.filter (fun σ => σ a = c ∧ σ b = d)

lemma fib_card {m : ℕ} (a b c d a' b' c' d' : Fin m) (hab : a ≠ b) (hcd : c ≠ d)
    (hab' : a' ≠ b') (hcd' : c' ≠ d') : (fib a b c d).card = (fib a' b' c' d').card := by
  obtain ⟨τ, h1, h2⟩ := exists_perm_pair c d c' d' hcd hcd'
  obtain ⟨ρ, h3, h4⟩ := exists_perm_pair a' b' a b hab' hab
  apply Finset.card_nbij' (fun σ => τ * σ * ρ) (fun σ => τ⁻¹ * σ * ρ⁻¹)
  · intro σ hσ
    simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.mul_apply] at hσ ⊢
    exact ⟨by rw [h3, hσ.1, h1], by rw [h4, hσ.2, h2]⟩
  · intro σ hσ
    simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.mul_apply] at hσ ⊢
    have e3 : ρ⁻¹ a = a' := by rw [← h3]; simp
    have e4 : ρ⁻¹ b = b' := by rw [← h4]; simp
    exact ⟨by rw [e3, hσ.1, ← h1]; simp, by rw [e4, hσ.2, ← h2]; simp⟩
  · intro σ _
    show τ⁻¹ * (τ * σ * ρ) * ρ⁻¹ = σ
    group
  · intro σ _
    show τ * (τ⁻¹ * σ * ρ⁻¹) * ρ = σ
    group

lemma fib_sum {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    ∑ p ∈ (univ : Finset (Fin m)).offDiag, (fib a b p.1 p.2).card = m.factorial := by
  have hc : (univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have H : ((univ : Finset (Equiv.Perm (Fin m))) : Set (Equiv.Perm (Fin m))).MapsTo
      (fun σ => (σ a, σ b)) ((univ : Finset (Fin m)).offDiag : Set (Fin m × Fin m)) := by
    intro σ _
    simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and]
    exact fun h => hab (σ.injective h)
  rw [← hc, Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro p _
  unfold fib
  congr 1
  ext σ
  simp [Prod.ext_iff]

/-- The cover of the glued graph: `H1` on `A`, and `H2` with every fibre relabelled by `σ`
on `B`. -/
def glue {V : Type} (A B : Set V) {m : ℕ} (H1 : SimpleGraph (A × Fin m))
    (H2 : SimpleGraph (B × Fin m)) (σ : Equiv.Perm (Fin m)) : SimpleGraph (V × Fin m) where
  Adj p q := (∃ hx : p.1 ∈ A, ∃ hy : q.1 ∈ A, H1.Adj (⟨p.1, hx⟩, p.2) (⟨q.1, hy⟩, q.2)) ∨
    (∃ hx : p.1 ∈ B, ∃ hy : q.1 ∈ B, H2.Adj (⟨p.1, hx⟩, σ.symm p.2) (⟨q.1, hy⟩, σ.symm q.2))
  symm := ⟨fun p q h => by
    rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · exact Or.inr ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
    · exact h.ne rfl
    · exact h.ne rfl⟩

/-- Joining a coloring on `A` and one on `B`. -/
noncomputable def joinCol {V : Type} {A B : Set V} (hcov : ∀ x, x ∈ A ∨ x ∈ B) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (f1 : A → Fin m) (f2 : B → Fin m) : V → Fin m :=
  fun x => by
    classical
    exact if h : x ∈ A then f1 ⟨x, h⟩ else σ (f2 ⟨x, (hcov x).resolve_left h⟩)

lemma joinCol_A {V : Type} {A B : Set V} (hcov : ∀ x, x ∈ A ∨ x ∈ B) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (f1 : A → Fin m) (f2 : B → Fin m) (x : V) (hx : x ∈ A) :
    joinCol hcov σ f1 f2 x = f1 ⟨x, hx⟩ := by
  unfold joinCol
  simp [hx]

lemma joinCol_nA {V : Type} {A B : Set V} (hcov : ∀ x, x ∈ A ∨ x ∈ B) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (f1 : A → Fin m) (f2 : B → Fin m) (x : V) (hx : x ∉ A) :
    joinCol hcov σ f1 f2 x = σ (f2 ⟨x, (hcov x).resolve_left hx⟩) := by
  unfold joinCol
  simp [hx]

theorem glue_main {V : Type} [Finite V] (G : SimpleGraph V) (A B : Set V) (u v : V)
    (huv : G.Adj u v) (hAB : A ∩ B = {u, v}) (hU : A ∪ B = Set.univ)
    (m : ℕ) (hm : 2 ≤ m) :
    dpColorFn G m * (m * (m - 1)) ≤ dpColorFn (G.induce A) m * dpColorFn (G.induce B) m := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  have hmem : ∀ x, x ∈ A → x ∈ B → x = u ∨ x = v := by
    intro x ha hb
    have hx : x ∈ A ∩ B := ⟨ha, hb⟩
    rw [hAB] at hx
    simpa using hx
  have huAB : u ∈ A ∩ B := by rw [hAB]; simp
  have hvAB : v ∈ A ∩ B := by rw [hAB]; simp
  have hcov : ∀ x, x ∈ A ∨ x ∈ B := by
    intro x
    have hx : x ∈ A ∪ B := by rw [hU]; trivial
    exact hx
  obtain ⟨H1, hc1, hn1, hu1⟩ :=
    normalize (G.induce A) m ⟨u, huAB.1⟩ ⟨v, hvAB.1⟩ huv
  obtain ⟨H2, hc2, hn2, hu2⟩ :=
    normalize (G.induce B) m ⟨u, huAB.2⟩ ⟨v, hvAB.2⟩ huv
  -- the two edge matchings agree
  have mixed : ∀ σ : Equiv.Perm (Fin m), ∀ x y (hx : x ∈ A) (hy : y ∈ A) (hx' : x ∈ B)
      (hy' : y ∈ B) (i j k : Fin m), G.Adj x y → H1.Adj (⟨x, hx⟩, i) (⟨y, hy⟩, j) →
      H2.Adj (⟨x, hx'⟩, σ.symm i) (⟨y, hy'⟩, σ.symm k) → j = k := by
    intro σ x y hx hy hx' hy' i j k hG h1 h2
    rcases hmem x hx hx' with hxu | hxv <;> rcases hmem y hy hy' with hyu | hyv
    · exact absurd (hxu.trans hyu.symm) hG.ne
    · have ex1 : (⟨x, hx⟩ : A) = ⟨u, huAB.1⟩ := Subtype.ext hxu
      have ey1 : (⟨y, hy⟩ : A) = ⟨v, hvAB.1⟩ := Subtype.ext hyv
      have ex2 : (⟨x, hx'⟩ : B) = ⟨u, huAB.2⟩ := Subtype.ext hxu
      have ey2 : (⟨y, hy'⟩ : B) = ⟨v, hvAB.2⟩ := Subtype.ext hyv
      rw [ex1, ey1] at h1
      rw [ex2, ey2] at h2
      rw [← (hu1 i j).1 h1]
      exact σ.symm.injective ((hu2 _ _).1 h2)
    · have ex1 : (⟨x, hx⟩ : A) = ⟨v, hvAB.1⟩ := Subtype.ext hxv
      have ey1 : (⟨y, hy⟩ : A) = ⟨u, huAB.1⟩ := Subtype.ext hyu
      have ex2 : (⟨x, hx'⟩ : B) = ⟨v, hvAB.2⟩ := Subtype.ext hxv
      have ey2 : (⟨y, hy'⟩ : B) = ⟨u, huAB.2⟩ := Subtype.ext hyu
      rw [ex1, ey1] at h1
      rw [ex2, ey2] at h2
      have e1 := (hu1 j i).1 h1.symm
      have e2 := (hu2 _ _).1 h2.symm
      rw [e1]
      exact (σ.symm.injective e2).symm
    · exact absurd (hxv.trans hyv.symm) hG.ne
  have hKc : ∀ σ, IsCover G m (glue A B H1 H2 σ) := by
    intro σ
    refine ⟨fun x y i j h => ?_, fun x y i j k h1 h2 => ?_⟩
    · rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
      · exact hc1.1 _ _ _ _ h
      · exact hc2.1 _ _ _ _ h
    · have hG : G.Adj x y := by
        rcases h1 with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
        · exact hc1.1 _ _ _ _ h
        · exact hc2.1 _ _ _ _ h
      rcases h1 with ⟨hx, hy, h1⟩ | ⟨hx, hy, h1⟩ <;>
      rcases h2 with ⟨hx', hy', h2⟩ | ⟨hx', hy', h2⟩
      · exact hc1.2 _ _ _ _ _ h1 h2
      · exact mixed σ x y hx hy hx' hy' i j k hG h1 h2
      · exact (mixed σ x y hx' hy' hx hy i k j hG h2 h1).symm
      · exact σ.symm.injective (hc2.2 _ _ _ _ _ h1 h2)
  -- colorings of the glued cover are pairs of colorings agreeing on the edge
  let C1 : Finset (A → Fin m) := univ.filter (IsDPColoring H1)
  let C2 : Finset (B → Fin m) := univ.filter (IsDPColoring H2)
  let uA : A := ⟨u, huAB.1⟩
  let vA : A := ⟨v, hvAB.1⟩
  let uB : B := ⟨u, huAB.2⟩
  let vB : B := ⟨v, hvAB.2⟩
  have jB : ∀ σ : Equiv.Perm (Fin m), ∀ q : (A → Fin m) × (B → Fin m),
      σ (q.2 uB) = q.1 uA → σ (q.2 vB) = q.1 vA →
      ∀ x (hx : x ∈ B), joinCol hcov σ q.1 q.2 x = σ (q.2 ⟨x, hx⟩) := by
    intro σ q hqu hqv x hx
    by_cases hA : x ∈ A
    · rw [joinCol_A hcov σ q.1 q.2 x hA]
      rcases hmem x hA hx with hxu | hxv
      · have e1 : (⟨x, hA⟩ : A) = uA := Subtype.ext hxu
        have e2 : (⟨x, hx⟩ : B) = uB := Subtype.ext hxu
        rw [e1, e2]; exact hqu.symm
      · have e1 : (⟨x, hA⟩ : A) = vA := Subtype.ext hxv
        have e2 : (⟨x, hx⟩ : B) = vB := Subtype.ext hxv
        rw [e1, e2]; exact hqv.symm
    · rw [joinCol_nA hcov σ q.1 q.2 x hA]
  have hcount : ∀ σ : Equiv.Perm (Fin m), numColorings (glue A B H1 H2 σ) =
      ((C1 ×ˢ C2).filter (fun q => σ (q.2 uB) = q.1 uA ∧ σ (q.2 vB) = q.1 vA)).card := by
    intro σ
    rw [num_eq]
    apply Finset.card_nbij' (fun c => ((fun x : A => c x), (fun x : B => σ.symm (c x))))
      (fun q => joinCol hcov σ q.1 q.2)
    · intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, C1, C2] at hc ⊢
      refine ⟨⟨fun x y h => hc x.1 y.1 (Or.inl ⟨x.2, y.2, h⟩),
        fun x y h => hc x.1 y.1 (Or.inr ⟨x.2, y.2, h⟩)⟩, ?_, ?_⟩ <;> simp [uA, uB, vA, vB]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, C1, C2] at hq ⊢
      obtain ⟨⟨hq1, hq2⟩, hqu, hqv⟩ := hq
      intro x y h
      rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
      · try dsimp only at hx hy h
        rw [joinCol_A hcov σ q.1 q.2 x hx, joinCol_A hcov σ q.1 q.2 y hy] at h
        exact hq1 _ _ h
      · try dsimp only at hx hy h
        rw [jB σ q hqu hqv x hx, jB σ q hqu hqv y hy] at h
        simp only [Equiv.symm_apply_apply] at h
        exact hq2 _ _ h
    · intro c _
      funext x
      show joinCol hcov σ (fun x : A => c x) (fun x : B => σ.symm (c x)) x = c x
      by_cases hA : x ∈ A
      · rw [joinCol_A hcov σ _ _ x hA]
      · rw [joinCol_nA hcov σ _ _ x hA]
        simp
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, C1, C2] at hq
      obtain ⟨-, hqu, hqv⟩ := hq
      refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
      · exact joinCol_A hcov σ q.1 q.2 x.1 x.2
      · show σ.symm (joinCol hcov σ q.1 q.2 x.1) = q.2 x
        rw [jB σ q hqu hqv x.1 x.2]
        simp
  -- double counting
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  let a0 : Fin m := ⟨0, hm0⟩
  let b0 : Fin m := ⟨1, hm1⟩
  have hab0 : a0 ≠ b0 := by
    intro h
    have := congrArg Fin.val h
    simp [a0, b0] at this
  let F := (fib a0 b0 a0 b0).card
  have hF : F * (m * (m - 1)) = m.factorial := by
    have hconst : ∑ p ∈ (univ : Finset (Fin m)).offDiag, (fib a0 b0 p.1 p.2).card =
        ∑ p ∈ (univ : Finset (Fin m)).offDiag, F :=
      Finset.sum_congr rfl (fun p hp => fib_card a0 b0 p.1 p.2 a0 b0 a0 b0 hab0
        (Finset.mem_offDiag.1 hp).2.2 hab0 hab0)
    rw [← fib_sum a0 b0 hab0, hconst, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
    exact mul_comm _ _
  have hsum : ∑ σ : Equiv.Perm (Fin m), numColorings (glue A B H1 H2 σ) =
      C1.card * C2.card * F := by
    simp only [hcount]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.card_product, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Finset.mem_product, C1, C2, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have n1 : q.1 uA ≠ q.1 vA := by
      intro h
      apply hq1 uA vA
      rw [← h]
      exact (hu1 _ _).2 rfl
    have n2 : q.2 uB ≠ q.2 vB := by
      intro h
      apply hq2 uB vB
      rw [← h]
      exact (hu2 _ _).2 rfl
    rw [← Finset.card_filter]
    exact fib_card (q.2 uB) (q.2 vB) (q.1 uA) (q.1 vA) a0 b0 a0 b0 n2 n1 hab0 hab0
  have hlow : m.factorial * dpColorFn G m ≤ C1.card * C2.card * F := by
    rw [← hsum]
    have h1 : ∀ σ : Equiv.Perm (Fin m), dpColorFn G m ≤ numColorings (glue A B H1 H2 σ) :=
      fun σ => le_of_cover (hKc σ)
    calc m.factorial * dpColorFn G m
        = ∑ _σ : Equiv.Perm (Fin m), dpColorFn G m := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin]
      _ ≤ _ := Finset.sum_le_sum (fun σ _ => h1 σ)
  have hN1 : C1.card ≤ dpColorFn (G.induce A) m := by
    have e := num_eq H1; rw [e] at hn1; exact hn1
  have hN2 : C2.card ≤ dpColorFn (G.induce B) m := by
    have e := num_eq H2; rw [e] at hn2; exact hn2
  have hFpos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hF
      exact absurd hF.symm (Nat.factorial_ne_zero m)
    · exact h
  have key : F * (dpColorFn G m * (m * (m - 1))) ≤ F * (C1.card * C2.card) := by
    calc F * (dpColorFn G m * (m * (m - 1)))
        = m.factorial * dpColorFn G m := by rw [← hF]; ring
      _ ≤ C1.card * C2.card * F := hlow
      _ = F * (C1.card * C2.card) := by ring
  exact (Nat.le_of_mul_le_mul_left key hFpos).trans (Nat.mul_le_mul hN1 hN2)

end OMA.P_arxiv_2112_05316_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_05316_c2.main := by
  intro V _ G A B u v huv hAB hU _ m hm
  exact OMA.P_arxiv_2112_05316_c2.glue_main G A B u v huv hAB hU m hm
