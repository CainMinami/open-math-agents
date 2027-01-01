import FormalConjectures.Wikipedia.GracefulLabeling
import Mathlib

/-
# Graceful Tree Conjecture: concrete Fin (n + 1) bijection & non-caterpillar n >= 6 reduction

Reduces `GracefulLabeling.graceful_tree_conjecture` with zero over-strengthening:
1. Reindexes the universe-polymorphic finite tree `{V : Type*}` onto `Fin (n + 1) : Type 0`
   (`n = T.edgeFinset.card`, `Fintype.card V = n + 1` via `SimpleGraph.IsTree.card_edgeFinset`),
   eliminating `Sym2.lift`, `Int.natAbs`, and `T.edgeFinset.image = Finset.Icc 1 m` in favor of a
   concrete bijection `lab : Fin (n + 1) ≃ Fin (n + 1)` hitting every difference `1 <= d <= n`.
2. Proves via a maximum-length simple path (`non_caterpillar_six_le`) that every non-caterpillar
   tree has `6 <= n`.
3. Splits cleanly into:
   - `H1`: Rosa's 1967 caterpillar gracefulness theorem on `Fin (n + 1)`.
   - `H2`: Exact open core for non-caterpillar trees on `Fin (n + 1)` with `6 <= n`.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R5

open SimpleGraph

private lemma non_caterpillar_six_le {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (hnot_cat : ¬ ∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
      1 ≤ m ∧ Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) :
    6 ≤ n := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ p : Fin m → Fin (n + 1), Function.Injective p ∧
      ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)
  have hP1 : P 1 := ⟨fun _ => 0, fun i j _ => Fin.ext (by omega), fun i h => by omega⟩
  have hP_le : ∀ m, P m → m ≤ n + 1 := by
    rintro m ⟨p, hp, _⟩
    have := Fintype.card_le_of_injective p hp
    simpa using this
  let m : ℕ := Nat.findGreatest P (n + 1)
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (by omega) hP1
  have hPm : P m := Nat.findGreatest_spec (m := 1) (by omega) hP1
  have hm_max : ∀ m', m < m' → ¬ P m' := by
    intro m' hlt hPm'
    have hle := hP_le m' hPm'
    have := Nat.le_findGreatest hle hPm'
    omega
  rcases hPm with ⟨p, hp_inj, hp_adj⟩
  have hex_v : ∃ v : Fin (n + 1), (∀ i : Fin m, v ≠ p i) ∧ (∀ i : Fin m, ¬ T.Adj v (p i)) := by
    by_contra hall
    push Not at hall
    apply hnot_cat
    refine ⟨m, p, hm_ge1, hp_inj, hp_adj, fun v => ?_⟩
    by_cases h : ∃ i : Fin m, v = p i
    · exact Or.inl h
    · push Not at h
      exact Or.inr (hall v h)
  rcases hex_v with ⟨v, hv_not_on, hv_not_adj⟩
  obtain ⟨w, _, _⟩ := hT.existsUnique_path v (p ⟨0, by omega⟩)
  let Q : ℕ → Prop := fun k => k ≤ w.length ∧ ∃ r : Fin m, w.getVert k = p r
  have hQ_ex : ∃ k, Q k := ⟨w.length, le_rfl, ⟨0, by omega⟩, w.getVert_length⟩
  let k : ℕ := Nat.find hQ_ex
  have hk_spec : Q k := Nat.find_spec hQ_ex
  have hk_min : ∀ j < k, ¬ Q j := fun j hj => Nat.find_min hQ_ex hj
  rcases hk_spec with ⟨hk_le, r, hkr⟩
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, Walk.getVert_zero] at hkr
    exact hv_not_on r hkr
  have hk_ne1 : k ≠ 1 := by
    intro h1
    have hadj01 : T.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
    rw [h1] at hkr
    rw [Walk.getVert_zero, hkr] at hadj01
    exact hv_not_adj r hadj01
  have hk_ge2 : 2 ≤ k := by omega
  let x : Fin (n + 1) := w.getVert (k - 2)
  let y : Fin (n + 1) := w.getVert (k - 1)
  have hxy_adj : T.Adj x y := by
    have := w.adj_getVert_succ (i := k - 2) (by omega)
    simpa [x, y, show k - 2 + 1 = k - 1 by omega] using this
  have hyr_adj : T.Adj y (p r) := by
    have := w.adj_getVert_succ (i := k - 1) (by omega)
    simpa [y, show k - 1 + 1 = k by omega, hkr] using this
  have hx_not_on : ∀ i : Fin m, x ≠ p i := fun i h => hk_min (k - 2) (by omega) ⟨by omega, i, h⟩
  have hy_not_on : ∀ i : Fin m, y ≠ p i := fun i h => hk_min (k - 1) (by omega) ⟨by omega, i, h⟩
  have hxy_ne : x ≠ y := hxy_adj.ne
  have hr_ge2 : 2 ≤ r.val := by
    by_contra hr_lt
    let m' : ℕ := m - r.val + 2
    have hm'_gt : m < m' := by omega
    apply hm_max m' hm'_gt
    let q : Fin m' → Fin (n + 1) := fun i =>
      if h0 : i.val = 0 then x
      else if h1 : i.val = 1 then y
      else p ⟨r.val + (i.val - 2), by omega⟩
    refine ⟨q, ?_, ?_⟩
    · intro i j hij
      dsimp only [q] at hij
      split_ifs at hij with hi0 hi1 hj0 hj1 hj0 hj1 hj0 hj1
      · exact Fin.ext (by omega)
      · exact (hxy_ne hij).elim
      · exact (hx_not_on _ hij).elim
      · exact (hxy_ne hij.symm).elim
      · exact Fin.ext (by omega)
      · exact (hy_not_on _ hij).elim
      · exact (hx_not_on _ hij.symm).elim
      · exact (hy_not_on _ hij.symm).elim
      · have := congrArg Fin.val (hp_inj hij)
        dsimp only at this
        exact Fin.ext (by omega)
    · intro i hi
      dsimp only [q]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, show (0 : ℕ) + 1 ≠ 0 by omega,
          show (0 : ℕ) + 1 = 1 by omega]
        exact hxy_adj
      · by_cases hi1 : i.val = 1
        · simp only [hi1, ↓reduceDIte, show (1 : ℕ) + 1 ≠ 0 by omega,
            show (1 : ℕ) + 1 ≠ 1 by omega]
          have hr_eq : (⟨r.val + (1 + 1 - 2), by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
          rw [hr_eq]
          exact hyr_adj
        · simp only [hi0, hi1, ↓reduceDIte, show i.val + 1 ≠ 0 by omega,
            show i.val + 1 ≠ 1 by omega]
          have hstep := hp_adj ⟨r.val + (i.val - 2), by omega⟩ (by dsimp only; omega)
          have hidx : (⟨r.val + (i.val - 2) + 1, by omega⟩ : Fin m) =
              ⟨r.val + (i.val + 1 - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx] at hstep
          exact hstep
  have hr_lt : r.val + 2 < m := by
    by_contra hr_ge
    let m' : ℕ := r.val + 3
    have hm'_gt : m < m' := by omega
    apply hm_max m' hm'_gt
    let q : Fin m' → Fin (n + 1) := fun i =>
      if hlt : i.val ≤ r.val then p ⟨i.val, by omega⟩
      else if heq : i.val = r.val + 1 then y
      else x
    refine ⟨q, ?_, ?_⟩
    · intro i j hij
      dsimp only [q] at hij
      split_ifs at hij with hi hj hj hi2 hj2 hj2 hi2 hj2
      · have := congrArg Fin.val (hp_inj hij)
        dsimp only at this
        exact Fin.ext this
      · exact (hy_not_on _ hij.symm).elim
      · exact (hx_not_on _ hij.symm).elim
      · exact (hy_not_on _ hij).elim
      · exact Fin.ext (by omega)
      · exact (hxy_ne hij.symm).elim
      · exact (hx_not_on _ hij).elim
      · exact (hxy_ne hij).elim
      · exact Fin.ext (by omega)
    · intro i hi
      dsimp only [q]
      by_cases hi_lt : i.val < r.val
      · simp only [show i.val ≤ r.val by omega, show i.val + 1 ≤ r.val by omega, ↓reduceDIte]
        exact hp_adj ⟨i.val, by omega⟩ (by dsimp only; omega)
      · by_cases hi_eq : i.val = r.val
        · simp only [hi_eq, le_refl, show ¬ r.val + 1 ≤ r.val by omega, ↓reduceDIte]
          exact hyr_adj.symm
        · have hi_r1 : i.val = r.val + 1 := by omega
          simp only [hi_r1, show ¬ r.val + 1 ≤ r.val by omega,
            show ¬ r.val + 1 + 1 ≤ r.val by omega,
            show r.val + 1 + 1 ≠ r.val + 1 by omega, ↓reduceDIte]
          exact hxy_adj.symm
  have hm_ge5 : 5 ≤ m := by omega
  let S : Finset (Fin (n + 1)) := insert x (insert y (Finset.univ.image p))
  have hx_not_mem : x ∉ insert y (Finset.univ.image p) := by
    rw [Finset.mem_insert, Finset.mem_image, not_or]
    exact ⟨hxy_ne, fun ⟨i, _, hi⟩ => hx_not_on i hi.symm⟩
  have hy_not_mem : y ∉ Finset.univ.image p := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact hy_not_on i hi.symm
  have hScard : S.card = m + 2 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_insert_of_notMem hy_not_mem,
      Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hSle : S.card ≤ n + 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  omega

/-- Rosa (1967) caterpillar gracefulness theorem: every caterpillar tree on `Fin (n + 1)`
admits a graceful bijection `lab : Fin (n + 1) ≃ Fin (n + 1)`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin (n + 1))), T.IsTree →
    (∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
      1 ≤ m ∧ Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    ∃ lab : Fin (n + 1) ≃ Fin (n + 1),
      ∀ d : ℕ, 1 ≤ d → d ≤ n →
        ∃ u v : Fin (n + 1), T.Adj u v ∧ (lab u).val + d = (lab v).val

/-- Open core of the Graceful Tree Conjecture: every non-caterpillar tree on `Fin (n + 1)`
(`6 <= n`) admits a graceful bijection `lab : Fin (n + 1) ≃ Fin (n + 1)`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n →
    ∀ (T : SimpleGraph (Fin (n + 1))), T.IsTree →
      (¬ ∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
        1 ≤ m ∧ Function.Injective p ∧
        (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
        (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
      ∃ lab : Fin (n + 1) ≃ Fin (n + 1),
        ∀ d : ℕ, 1 ≤ d → d ≤ n →
          ∃ u v : Fin (n + 1), T.Adj u v ∧ (lab u).val + d = (lab v).val

theorem main : H1 → H2 → type_of% @GracefulLabeling.graceful_tree_conjecture := by
  intro h1 h2 V _ _ T _ hT
  let n : ℕ := T.edgeFinset.card
  have hV_card : Fintype.card V = n + 1 := by
    have := hT.card_edgeFinset
    omega
  let e : Fin (n + 1) ≃ V := (Fintype.equivFinOfCardEq hV_card).symm
  let T' : SimpleGraph (Fin (n + 1)) := T.comap e
  have hIso : T' ≃g T :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hT' : T'.IsTree := hIso.isTree_iff.mpr hT
  have hlab : ∃ lab : Fin (n + 1) ≃ Fin (n + 1),
      ∀ d : ℕ, 1 ≤ d → d ≤ n →
        ∃ u v : Fin (n + 1), T'.Adj u v ∧ (lab u).val + d = (lab v).val := by
    by_cases hcat : ∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
        1 ≤ m ∧ Function.Injective p ∧
        (∀ i : Fin m, (h : i.val + 1 < m) → T'.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
        (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T'.Adj v (p i))
    · exact h1 n T' hT' hcat
    · exact h2 n (non_caterpillar_six_le T' hT' hcat) T' hT' hcat
  rcases hlab with ⟨lab, hdiff⟩
  let f : V → ℕ := fun v => (lab (e.symm v)).val
  have hf_inj : Function.Injective f := fun a b hab =>
    e.symm.injective (lab.injective (Fin.ext hab))
  have hf_le : ∀ v : V, f v ≤ n := fun v => by
    have := (lab (e.symm v)).isLt
    dsimp only [f]
    omega
  refine ⟨f, hf_inj, hf_le, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨u, v, huv, hduv⟩ := hdiff d hd.1 hd.2
    refine Finset.mem_image.mpr ⟨s(e u, e v), T.mem_edgeFinset.mpr huv, ?_⟩
    change ((f (e u) : ℤ) - (f (e v) : ℤ)).natAbs = d
    have hfu : f (e u) = (lab u).val := by simp [f]
    have hfv : f (e v) = (lab v).val := by simp [f]
    rw [hfu, hfv]
    omega
  · simpa [n] using Finset.card_image_le (s := T.edgeFinset)

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R5
