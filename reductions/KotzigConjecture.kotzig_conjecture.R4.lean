import FormalConjectures.Paper.KotzigConjecture
import Mathlib

/-
# Kotzig's Conjecture: Rosa (1967) exact rho-labeling equivalence and non-caterpillar n >= 6 core

Reduces `KotzigConjecture.kotzig_conjecture` with zero over-strengthening:
1. Uses `SimpleGraph.IsTree.card_edgeFinset` to reindex `V : Type` onto `Fin (n + 1)` with an
   isomorphic tree `T' : SimpleGraph (Fin (n + 1))`.
2. Proves Rosa's 1967 exact bridge: a rho-labeling `g : Fin (n + 1) ↪ Fin (2 * n + 1)` whose
   cyclic edge-differences hit every `d ∈ {1, ..., n}` yields a cyclic decomposition
   `f i v = f 0 v + i` of `K_{2n+1}` into `2n + 1` pairwise edge-disjoint copies of `T`
   (surjectivity on `n` edges implies injectivity of cyclic edge-length, and oddness of `2n + 1`
   rules out reversed-endpoint overlaps `2 * (i - j) = 0`).
3. Proves via a maximum-length simple path that every non-caterpillar tree has `6 <= n`.
4. Splits cleanly into:
   - `H1`: Rosa's 1967 caterpillar rho-labeling theorem (proved via graceful labeling induction).
   - `H2`: Open core of Rosa's rho-labeling conjecture for non-caterpillar trees on `Fin (n + 1)`
     with `6 <= n` (strictly equivalent to Kotzig's conjecture on non-caterpillar trees).
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R4

open SimpleGraph

private def cycDist {n : ℕ} (x y : Fin (2 * n + 1)) : ℕ :=
  min ((y - x).val) ((x - y).val)

private lemma cycDist_symm {n : ℕ} (x y : Fin (2 * n + 1)) : cycDist x y = cycDist y x :=
  min_comm _ _

private lemma cycDist_add_right {n : ℕ} (x y i : Fin (2 * n + 1)) :
    cycDist (x + i) (y + i) = cycDist x y := by
  simp only [cycDist, add_sub_add_right_eq_sub]

private lemma fin_add_eq_zero_cases {n : ℕ} (a b : Fin (2 * n + 1)) (h : a + b = 0) :
    (a.val = 0 ∧ b.val = 0) ∨ a.val + b.val = 2 * n + 1 := by
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_zero] at hv
  rcases Nat.dvd_of_mod_eq_zero hv with ⟨q, hq⟩
  have ha := a.isLt
  have hb := b.isLt
  cases q with
  | zero => left; omega
  | succ q =>
    cases q with
    | zero => right; omega
    | succ q => exfalso; nlinarith

private lemma cycDist_le_n {n : ℕ} (x y : Fin (2 * n + 1)) : cycDist x y ≤ n := by
  unfold cycDist
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : (y - x).val ≠ 0 := fun h0 => hxy (sub_eq_zero.mp (Fin.ext h0)).symm
    rcases fin_add_eq_zero_cases (y - x) (x - y) (by abel) with ⟨h0, _⟩ | hsum
    · exact (hne h0).elim
    · omega

private lemma cycDist_pos_of_ne {n : ℕ} {x y : Fin (2 * n + 1)} (h : x ≠ y) :
    1 ≤ cycDist x y := by
  unfold cycDist
  have h1 : (y - x).val ≠ 0 := fun h0 => h (sub_eq_zero.mp (Fin.ext h0)).symm
  have h2 : (x - y).val ≠ 0 := fun h0 => h (sub_eq_zero.mp (Fin.ext h0))
  omega

private lemma cycDist_eq_of_add_mod {n : ℕ} (x y : Fin (2 * n + 1)) (d : ℕ)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hmod : (x.val + d) % (2 * n + 1) = y.val) :
    cycDist x y = d := by
  have hyx : (y - x).val = d := by
    have heq : x + ⟨d, by omega⟩ = y := by
      apply Fin.ext
      change (x.val + d) % (2 * n + 1) = y.val
      exact hmod
    have hsub : y - x = ⟨d, by omega⟩ := (eq_sub_of_add_eq' heq).symm
    rw [hsub]
  have hxy : (x - y).val = 2 * n + 1 - d := by
    rcases fin_add_eq_zero_cases (y - x) (x - y) (by abel) with ⟨h0, _⟩ | hsum
    · omega
    · omega
  unfold cycDist
  omega

private lemma fin_odd_two_mul_eq_zero {n : ℕ} (k : Fin (2 * n + 1)) (h : k + k = 0) : k = 0 := by
  rcases fin_add_eq_zero_cases k k h with ⟨h0, _⟩ | hsum
  · exact Fin.ext (by rw [Fin.val_zero]; exact h0)
  · omega

private lemma kotzig_of_rho_labeling {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (n : ℕ)
    (hn : T.edgeFinset.card = n) (e : Fin (n + 1) ≃ V)
    (g : Fin (n + 1) ↪ Fin (2 * n + 1))
    (hrho : ∀ d : ℕ, 1 ≤ d → d ≤ n →
      ∃ u v : Fin (n + 1), T.Adj (e u) (e v) ∧
        ((g u).val + d) % (2 * n + 1) = (g v).val) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let gV : V ↪ Fin (2 * n + 1) := e.symm.toEmbedding.trans g
  have hgV_e : ∀ u : Fin (n + 1), gV (e u) = g u := fun u => by simp [gV]
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    gV.trans (Equiv.addRight i).toEmbedding
  have hf_apply : ∀ i v, f i v = gV v + i := fun _ _ => rfl
  have hf_shift : ∀ i v, f i v = f 0 v + i := by
    intro i v; simp [hf_apply]
  -- Define cyclic edge length on Sym2 V
  let edgeLen : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v => cycDist (gV u) (gV v), fun u v => cycDist_symm _ _⟩
  -- edgeLen maps T.edgeFinset surjectively onto Finset.Icc 1 n
  have hsurj : Finset.Icc 1 n ⊆ T.edgeFinset.image edgeLen := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨u, v, hadj, hmod⟩ := hrho d hd.1 hd.2
    refine Finset.mem_image.mpr ⟨s(e u, e v), T.mem_edgeFinset.mpr hadj, ?_⟩
    change cycDist (gV (e u)) (gV (e v)) = d
    rw [hgV_e, hgV_e]
    exact cycDist_eq_of_add_mod (g u) (g v) d hd.1 hd.2 hmod
  have himg_sub : T.edgeFinset.image edgeLen ⊆ Finset.Icc 1 n := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨ed, hed, rfl⟩
    induction ed using Sym2.ind with
    | _ u v =>
      have hadj : T.Adj u v := T.mem_edgeFinset.mp hed
      have hne : gV u ≠ gV v := fun h => hadj.ne (gV.injective h)
      exact Finset.mem_Icc.mpr ⟨cycDist_pos_of_ne hne, cycDist_le_n _ _⟩
  have himg_eq : T.edgeFinset.image edgeLen = Finset.Icc 1 n :=
    Finset.Subset.antisymm himg_sub hsurj
  have hcard_eq : (T.edgeFinset.image edgeLen).card = T.edgeFinset.card := by
    rw [himg_eq, Nat.card_Icc, hn]; omega
  have hinj_len : Set.InjOn edgeLen (T.edgeFinset : Set (Sym2 V)) :=
    Finset.injOn_of_card_image_eq hcard_eq
  -- Pairwise disjointness
  have hdisj : Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ed hed1 hed2
    induction ed using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at hed1 hed2
      rcases hed1 with ⟨u1, v1, hadj1, hx1, hy1⟩
      rcases hed2 with ⟨u2, v2, hadj2, hx2, hy2⟩
      have hlen1 : edgeLen s(u1, v1) = cycDist x y := by
        change cycDist (gV u1) (gV v1) = cycDist x y
        rw [← cycDist_add_right _ _ i]
        change cycDist (f i u1) (f i v1) = cycDist x y
        rw [hx1, hy1]
      have hlen2 : edgeLen s(u2, v2) = cycDist x y := by
        change cycDist (gV u2) (gV v2) = cycDist x y
        rw [← cycDist_add_right _ _ j]
        change cycDist (f j u2) (f j v2) = cycDist x y
        rw [hx2, hy2]
      have heq_ed : s(u1, v1) = s(u2, v2) :=
        hinj_len (T.mem_edgeFinset.mpr hadj1) (T.mem_edgeFinset.mpr hadj2) (hlen1.trans hlen2.symm)
      rw [Sym2.eq_iff] at heq_ed
      rcases heq_ed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : gV u1 + i = gV u1 + j := hx1.trans hx2.symm
        exact hij (add_left_cancel this)
      · have h1 : gV u1 + i = gV v1 + j := hx1.trans hx2.symm
        have h2 : gV v1 + i = gV u1 + j := hy1.trans hy2.symm
        have hsum : (gV u1 + i) + (gV v1 + i) = (gV v1 + j) + (gV u1 + j) :=
          congrArg₂ (· + ·) h1 h2
        have h2ij : (i - j) + (i - j) = 0 := by
          have h3 : (gV u1 + gV v1) + (i + i) = (gV u1 + gV v1) + (j + j) := by
            calc
              (gV u1 + gV v1) + (i + i) = (gV u1 + i) + (gV v1 + i) := by abel
              _ = (gV v1 + j) + (gV u1 + j) := hsum
              _ = (gV u1 + gV v1) + (j + j) := by abel
          have h4 : i + i = j + j := add_left_cancel h3
          calc
            (i - j) + (i - j) = (i + i) - (j + j) := by abel
            _ = 0 := sub_eq_zero.mpr h4
        exact hij (sub_eq_zero.mp (fin_odd_two_mul_eq_zero (i - j) h2ij))
  -- Covering K_{2n+1}
  have hcover : ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
    ext x y
    simp only [SimpleGraph.iSup_adj, SimpleGraph.top_adj, SimpleGraph.map_adj]
    constructor
    · rintro ⟨i, u, v, hadj, rfl, rfl⟩
      exact fun h => hadj.ne ((f i).injective h)
    · intro hxy
      let d1 : ℕ := (y - x).val
      have hd1_pos : 1 ≤ d1 := by
        have hne : (y - x).val ≠ 0 := fun h0 => hxy (sub_eq_zero.mp (Fin.ext h0)).symm
        omega
      have hd1_lt : d1 < 2 * n + 1 := (y - x).isLt
      by_cases hle : d1 ≤ n
      · obtain ⟨u, v, hadj, hmod⟩ := hrho d1 hd1_pos hle
        have hguv : g u + ⟨d1, hd1_lt⟩ = g v := by
          apply Fin.ext
          change ((g u).val + d1) % (2 * n + 1) = (g v).val
          exact hmod
        have hd1_eq : (⟨d1, hd1_lt⟩ : Fin (2 * n + 1)) = y - x := Fin.ext rfl
        rw [hd1_eq] at hguv
        refine ⟨x - g u, e u, e v, hadj, ?_, ?_⟩
        · simp [hf_apply, hgV_e]
        · simp only [hf_apply, hgV_e, ← hguv]
          abel
      · let d2 : ℕ := (x - y).val
        have hsum_d : d1 + d2 = 2 * n + 1 := by
          rcases fin_add_eq_zero_cases (y - x) (x - y) (by abel) with ⟨h0, _⟩ | hsum
          · dsimp only [d1] at hd1_pos; omega
          · exact hsum
        have hd2_pos : 1 ≤ d2 := by omega
        have hd2_le : d2 ≤ n := by omega
        obtain ⟨u, v, hadj, hmod⟩ := hrho d2 hd2_pos hd2_le
        have hguv : g u + ⟨d2, by omega⟩ = g v := by
          apply Fin.ext
          change ((g u).val + d2) % (2 * n + 1) = (g v).val
          exact hmod
        have hd2_eq : (⟨d2, by omega⟩ : Fin (2 * n + 1)) = x - y := Fin.ext rfl
        rw [hd2_eq] at hguv
        refine ⟨y - g u, e v, e u, hadj.symm, ?_, ?_⟩
        · simp only [hf_apply, hgV_e, ← hguv]
          abel
        · simp [hf_apply, hgV_e]
  exact ⟨f, hf_shift, hdisj, hcover⟩

private lemma non_caterpillar_six_le {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (hnot_cat : ¬ ∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
      1 ≤ m ∧ Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) :
    6 ≤ n := by
  classical
  -- Existence of simple path of length m on Fin (n + 1)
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
  -- Since T is not a caterpillar, some vertex v is neither on p nor adjacent to any p i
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
  -- Take the unique simple path w from v to p 0
  obtain ⟨w, hw_path, _⟩ := hT.existsUnique_path v (p ⟨0, by omega⟩)
  -- Find first index k <= w.length where w.getVert k lies on p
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
  -- Show 2 <= r.val (otherwise x - y - p r - p (r+1) - ... - p (m-1) is longer than m)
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
  -- Symmetrically show r.val + 2 < m (otherwise p 0 - ... - p r - y - x is longer than m)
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
  -- Count at least m + 2 >= 7 distinct vertices in Fin (n + 1)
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

/-- Rosa (1967) caterpillar rho-labeling theorem: every caterpillar tree on `Fin (n + 1)`
admits a rho-labeling into `Fin (2 * n + 1)` hitting every cyclic difference `1 <= d <= n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin (n + 1))), T.IsTree →
    (∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
      1 ≤ m ∧ Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1),
      ∀ d : ℕ, 1 ≤ d → d ≤ n →
        ∃ u v : Fin (n + 1), T.Adj u v ∧ ((g u).val + d) % (2 * n + 1) = (g v).val

/-- Open core of Kotzig's conjecture (equivalently Rosa's rho-labeling conjecture): every
non-caterpillar tree on `Fin (n + 1)` (`6 <= n`) admits a rho-labeling into `Fin (2 * n + 1)`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n →
    ∀ (T : SimpleGraph (Fin (n + 1))), T.IsTree →
      (¬ ∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
        1 ≤ m ∧ Function.Injective p ∧
        (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
        (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
      ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1),
        ∀ d : ℕ, 1 ≤ d → d ≤ n →
          ∃ u v : Fin (n + 1), T.Adj u v ∧ ((g u).val + d) % (2 * n + 1) = (g v).val

theorem main : H1 → H2 → type_of% @KotzigConjecture.kotzig_conjecture := by
  intro h1 h2 V _ T hT n hn
  letI : Fintype V := Fintype.ofFinite V
  classical
  have hedge_card : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact hn
  have hV_card : Fintype.card V = n + 1 := by
    have := hT.card_edgeFinset
    omega
  let e : Fin (n + 1) ≃ V := (Fintype.equivFinOfCardEq hV_card).symm
  let T' : SimpleGraph (Fin (n + 1)) := T.comap e
  have hIso : T' ≃g T :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hT' : T'.IsTree := (hIso.isTree_iff).mpr hT
  have hrho : ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1),
      ∀ d : ℕ, 1 ≤ d → d ≤ n →
        ∃ u v : Fin (n + 1), T'.Adj u v ∧ ((g u).val + d) % (2 * n + 1) = (g v).val := by
    by_cases hcat : ∃ (m : ℕ) (p : Fin m → Fin (n + 1)),
        1 ≤ m ∧ Function.Injective p ∧
        (∀ i : Fin m, (h : i.val + 1 < m) → T'.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
        (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T'.Adj v (p i))
    · exact h1 n T' hT' hcat
    · exact h2 n (non_caterpillar_six_le T' hT' hcat) T' hT' hcat
  rcases hrho with ⟨g, hg⟩
  exact kotzig_of_rho_labeling T hT n hedge_card e g hg

end OMA.R_KotzigConjecture_kotzig_conjecture_R4
