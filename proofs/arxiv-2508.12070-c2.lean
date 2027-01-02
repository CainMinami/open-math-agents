import OMAStatements.S_arxiv_2508_12070_c2
import Mathlib

namespace OMAProof.S_arxiv_2508_12070_c2

open OMA.S_arxiv_2508_12070_c2
open scoped ENNReal
open Classical

/-- `x` is an eigenvector of `G` with eigenvalue `μ`. -/
def Eig {n : ℕ} (G : SimpleGraph (Fin n)) (μ : ℝ) (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∀ u, ∑ v ∈ G.neighborFinset u, x v = μ * x u

theorem mem_spec {n : ℕ} (G : SimpleGraph (Fin n)) (μ : ℝ) :
    μ ∈ spectrum ℝ (G.adjMatrix ℝ) ↔ ∃ x, Eig G μ x := by
  rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv (Pi.basisFun ℝ (Fin n))),
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    refine ⟨x, hx.2, fun u => ?_⟩
    have h1 := congrFun hx.apply_eq_smul u
    rw [← SimpleGraph.adjMatrix_mulVec_apply (α := ℝ)]
    exact h1
  · rintro ⟨x, hx, h⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hx⟩
    rw [Module.End.mem_eigenspace_iff]
    ext u
    have h1 := h u
    rw [← SimpleGraph.adjMatrix_mulVec_apply (α := ℝ)] at h1
    exact h1

theorem rho_eq {n : ℕ} (G : SimpleGraph (Fin n)) : rho G = ⨆ k ∈ spectrum ℝ (G.adjMatrix ℝ), (‖k‖₊ : ℝ≥0∞) := by
  unfold rho spectralRadius
  rfl

theorem le_rho {n : ℕ} {G : SimpleGraph (Fin n)} {μ : ℝ} {x : Fin n → ℝ} (h : Eig G μ x) (h0 : 0 ≤ μ) :
    ENNReal.ofReal μ ≤ rho G := by
  rw [rho_eq]
  have : ENNReal.ofReal μ = (‖μ‖₊ : ℝ≥0∞) := by
    rw [← Real.enorm_eq_ofReal h0]; rfl
  rw [this]
  exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℝ (G.adjMatrix ℝ)) => (‖k‖₊ : ℝ≥0∞)) μ ((mem_spec G μ).2 ⟨x, h⟩)

theorem rho_le {n : ℕ} {G : SimpleGraph (Fin n)} {C : ℝ} (h : ∀ μ x, Eig G μ x → |μ| ≤ C) :
    rho G ≤ ENNReal.ofReal C := by
  rw [rho_eq]
  refine iSup₂_le fun k hk => ?_
  obtain ⟨x, hx⟩ := (mem_spec G k).1 hk
  have h1 := h k x hx
  have : (‖k‖₊ : ℝ≥0∞) = ENNReal.ofReal |k| := by
    rw [← Real.enorm_eq_ofReal (abs_nonneg k), Real.enorm_abs]; rfl
  rw [this]
  exact ENNReal.ofReal_le_ofReal h1

/-- An entry of largest modulus. -/
theorem big {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : ∃ u, 0 < |x u| ∧ ∀ v, |x v| ≤ |x u| := by
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hx
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun v => |x v|) ⟨w, Finset.mem_univ _⟩
  exact ⟨u, lt_of_lt_of_le (abs_pos.2 hw) (hu w (Finset.mem_univ _)), fun v => hu v (Finset.mem_univ _)⟩

theorem sum_nb {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (C : ℝ) (h : ∀ v, |x v| ≤ C) (u : Fin n) :
    |∑ v ∈ G.neighborFinset u, x v| ≤ G.degree u * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C fun v _ => h v).trans ?_
  simp

theorem size_eq {n : ℕ} (G : SimpleGraph (Fin n)) : size G = G.edgeFinset.card := by
  unfold size
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]; rfl

theorem rho_le_deg {n : ℕ} {G : SimpleGraph (Fin n)} {d : ℕ} (h : ∀ u, G.degree u ≤ d) :
    rho G ≤ ENNReal.ofReal d := by
  refine rho_le fun μ x hx => ?_
  obtain ⟨u, hu, hm⟩ := big hx.1
  have h1 := sum_nb G x _ hm u
  rw [hx.2 u, abs_mul] at h1
  have h2 : |μ| ≤ G.degree u := le_of_mul_le_mul_right h1 hu
  exact h2.trans (by exact_mod_cast h u)

/-- In a triangle-free graph the degrees of the neighbours of a vertex add up to at most the number of edges. -/
theorem nb_deg {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.CliqueFree 3) (u : Fin n) :
    ∑ v ∈ G.neighborFinset u, G.degree v ≤ G.edgeFinset.card := by
  simp only [← G.card_incidenceFinset_eq_degree]
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card ?_
    intro e he
    obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 he
    exact G.incidenceFinset_subset v hv
  · intro v hv w hw hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    rw [SimpleGraph.mem_incidenceFinset] at h1 h2
    have h3 := G.adj_of_mem_incidenceSet hvw h1 h2
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv hw
    exact SimpleGraph.is3Clique_iff.2 ⟨u, v, w, hv, hw, h3, rfl⟩ |> h _

/-- Nosal's theorem. -/
theorem nosal {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.CliqueFree 3) : rho G ≤ ENNReal.ofReal (Real.sqrt (size G)) := by
  refine rho_le fun μ x hx => ?_
  obtain ⟨u, hu, hm⟩ := big hx.1
  have h1 : |μ * (μ * x u)| ≤ size G * |x u| := by
    rw [← hx.2 u, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ v ∈ G.neighborFinset u, |μ * x v| ≤ G.degree v * |x u| := fun v _ => by
      rw [← hx.2 v]; exact sum_nb G x _ hm v
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul, size_eq]
    gcongr
    exact_mod_cast nb_deg h u
  rw [← mul_assoc, abs_mul, abs_mul_self] at h1
  have h3 := le_of_mul_le_mul_right h1 hu
  exact Real.abs_le_sqrt (by nlinarith)

def Tu (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.turanGraph n 2

theorem Tu_adj {n : ℕ} (v w : Fin n) : (Tu n).Adj v w ↔ v.val % 2 ≠ w.val % 2 := Iff.rfl

def ev (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val % 2 = 0
def od (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val % 2 = 1

theorem nb_even {n : ℕ} (u : Fin n) (h : u.val % 2 = 0) : (Tu n).neighborFinset u = od n := by
  ext v; simp [od, Tu_adj]; omega

theorem nb_odd {n : ℕ} (u : Fin n) (h : u.val % 2 = 1) : (Tu n).neighborFinset u = ev n := by
  ext v; simp [ev, Tu_adj]; omega

theorem size_Tu (n : ℕ) : size (Tu n) = (ev n).card * (od n).card := by
  have h := (Tu n).sum_degrees_eq_twice_card_edges
  have h1 : ∀ u, (Tu n).degree u = if u.val % 2 = 0 then (od n).card else (ev n).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with h
    · rw [nb_even u h]
    · rw [nb_odd u (by omega)]
  simp only [h1] at h
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h
  have h2 : (Finset.univ.filter fun u : Fin n => ¬ u.val % 2 = 0) = od n := by
    ext v; simp [od]
  rw [h2] at h
  have h3 : (Finset.univ.filter fun u : Fin n => u.val % 2 = 0) = ev n := rfl
  rw [h3] at h
  rw [size_eq]
  have : 2 * (Tu n).edgeFinset.card = 2 * ((ev n).card * (od n).card) := by
    rw [mul_comm (od n).card] at h
    convert h.symm using 1
    ring
  omega

theorem rho_Tu (n : ℕ) : ENNReal.ofReal (Real.sqrt (size (Tu n))) ≤ rho (Tu n) := by
  rw [size_Tu]
  set a := (ev n).card with ha
  set b := (od n).card with hb
  by_cases h0 : a * b = 0
  · simp [h0]
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun q => h0 (by simp [q])
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun q => h0 (by simp [q])
  refine le_rho (x := fun v => if v.val % 2 = 0 then √b else √a) ⟨?_, ?_⟩ (Real.sqrt_nonneg _)
  · obtain ⟨v, hv⟩ := Finset.card_pos.1 ha0
    intro q
    have := congrFun q v
    have hv' : v.val % 2 = 0 := by simpa [ev] using hv
    simp only [hv', if_true, Pi.zero_apply] at this
    have : 0 < √(b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hb0)
    linarith
  · intro u
    have sa : √(a : ℝ) * √a = a := Real.mul_self_sqrt (by positivity)
    have sb : √(b : ℝ) * √b = b := Real.mul_self_sqrt (by positivity)
    have sab : √((a * b : ℕ) : ℝ) = √a * √b := by push_cast; exact Real.sqrt_mul (by positivity) _
    rw [sab]
    by_cases h : u.val % 2 = 0
    · rw [nb_even u h, Finset.sum_congr rfl (g := fun _ => √(a : ℝ)), Finset.sum_const, ← hb]
      · simp only [h, if_true, nsmul_eq_mul]
        rw [mul_assoc, sb]; ring
      · intro v hv
        have : v.val % 2 = 1 := by simpa [od] using hv
        simp [this]
    · rw [nb_odd u (by omega), Finset.sum_congr rfl (g := fun _ => √(b : ℝ)), Finset.sum_const, ← ha]
      · simp only [h, if_false, nsmul_eq_mul]
        rw [mul_right_comm, sa]
      · intro v hv
        have : v.val % 2 = 0 := by simpa [ev] using hv
        simp [this]

theorem mantel {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.CliqueFree 3) : size G ≤ size (Tu n) := by
  have := (SimpleGraph.isTuranMaximal_turanGraph (n := n) (r := 2) two_pos).2 h
  rw [size_eq, size_eq]
  have e : Tu n = SimpleGraph.turanGraph n 2 := rfl
  convert this

theorem rho_iso {n : ℕ} {G G' : SimpleGraph (Fin n)} (f : G ≃g G') : rho G' ≤ rho G := by
  rw [rho_eq G']
  refine iSup₂_le fun k hk => ?_
  obtain ⟨x, hx⟩ := (mem_spec G' k).1 hk
  rw [rho_eq]
  refine le_iSup₂ (f := fun k (_ : k ∈ spectrum ℝ (G.adjMatrix ℝ)) => (‖k‖₊ : ℝ≥0∞)) k
    ((mem_spec G k).2 ⟨x ∘ f, ?_, fun u => ?_⟩)
  · intro q
    apply hx.1
    ext v
    have := congrFun q (f.symm v)
    simpa using this
  · rw [Function.comp, ← hx.2 (f u)]
    refine Finset.sum_bij (fun v _ => f v) ?_ ?_ ?_ ?_
    · intro v hv; simpa [f.map_adj_iff] using hv
    · intro v _ w _ h; exact f.injective h
    · intro w hw
      refine ⟨f.symm w, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      rw [← f.map_adj_iff]; simpa using hw
    · intro v _; rfl

theorem free_triangle {n : ℕ} {G : SimpleGraph (Fin n)} {F : Family} (h : triangle ∈ F) (hG : FreeOf F G) :
    G.CliqueFree 3 := (SimpleGraph.cliqueFree_iff_top_free (β := Fin 3)).2 (hG _ h)

theorem free_Tu {n : ℕ} {F : Family} (h : ∀ H ∈ F, ¬ H.2.IsBipartite) : FreeOf F (Tu n) := by
  rintro H hH ⟨f⟩
  refine h H hH ?_
  have : (Tu n).Colorable 2 := ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ two_pos⟩)
    fun {v w} hvw q => hvw (by simpa using q)⟩
  exact this.of_hom f.toHom

theorem pos {F : Family} (h : triangle ∈ F) (h2 : ∀ H ∈ F, ¬ H.2.IsBipartite) (n : ℕ) : SPEX n F = EX n F := by
  ext G
  constructor
  · rintro ⟨hG, hmax⟩
    refine ⟨hG, fun G' hG' => (mantel (free_triangle h hG')).trans ?_⟩
    have h3 := ((rho_Tu n).trans (hmax _ (free_Tu h2))).trans (nosal (free_triangle h hG))
    rw [ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _), Real.sqrt_le_sqrt_iff (by positivity)] at h3
    exact_mod_cast h3
  · rintro ⟨hG, hmax⟩
    have hc := free_triangle h hG
    refine ⟨hG, fun G' hG' => ?_⟩
    have hT : G.IsTuranMaximal 2 := by
      refine ⟨hc, fun G' _ hG' => ?_⟩
      have := (mantel hG').trans (hmax _ (free_Tu h2))
      rw [size_eq, size_eq] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> congr!
    obtain ⟨f⟩ := hT.nonempty_iso_turanGraph
    have e : Fintype.card (Fin n) = n := Fintype.card_fin n
    have f' : Nonempty (G ≃g Tu n) := by
      rw [e] at f; exact ⟨f⟩
    obtain ⟨f'⟩ := f'
    refine ((nosal (free_triangle h hG')).trans ?_).trans ((rho_Tu n).trans (rho_iso f'))
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    exact_mod_cast mantel (free_triangle h hG')

/-- `k` disjoint complete graphs on `r` vertices and isolated vertices. -/
def bl (n r k : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x.val < k * r ∧ y.val < k * r ∧ x.val / r = y.val / r
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem bl_adj {n r k : ℕ} (x y : Fin n) :
    (bl n r k).Adj x y ↔ x ≠ y ∧ x.val < k * r ∧ y.val < k * r ∧ x.val / r = y.val / r := Iff.rfl

theorem bl_free {n r k : ℕ} (hr : 2 ≤ r) {F : Family} (h : ∀ H ∈ F, H.2.Connected ∧ r + 1 ≤ H.1) :
    FreeOf F (bl n r k) := by
  rintro H hH ⟨f⟩
  obtain ⟨hc, hr1⟩ := h H hH
  have key : ∀ v w, H.2.Reachable v w → (f v).val / r = (f w).val / r := by
    rintro v w ⟨p⟩
    induction p with
    | nil => rfl
    | cons ha _ ih =>
      have q : (bl n r k).Adj _ _ := f.toHom.map_adj ha
      exact q.2.2.2.trans ih
  let v₀ : Fin H.1 := ⟨0, by omega⟩
  have hinj : Function.Injective fun v : Fin H.1 => (⟨(f v).val % r, Nat.mod_lt _ (by omega)⟩ : Fin r) := by
    intro v w q
    have q1 : (f v).val % r = (f w).val % r := by simpa using q
    have q2 := key v w (hc.preconnected v w)
    have : (f v).val = (f w).val := by
      rw [← Nat.div_add_mod (f v).val r, ← Nat.div_add_mod (f w).val r, q1, q2]
    exact f.injective (Fin.ext this)
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

theorem star_deg {n r : ℕ} {G : SimpleGraph (Fin n)} (h : (OMA.S_arxiv_2508_12070_c2.star r).2.Free G) (u : Fin n) : G.degree u ≤ r - 1 := by
  by_contra hd
  have hd' : r ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  apply h
  obtain ⟨S, hS, hS'⟩ := Finset.exists_subset_card_eq hd'
  let g := S.equivFinOfCardEq hS'
  have hg : ∀ i, G.Adj u (g.symm i) := fun i => by
    have := hS (g.symm i).2
    simpa using this
  let φ : Fin (r + 1) → Fin n := Fin.cons u fun i => (g.symm i).1
  have hφ0 : φ 0 = u := rfl
  have hφs : ∀ i : Fin r, φ i.succ = (g.symm i).1 := fun i => rfl
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · intro a b hab
    replace hab := SimpleGraph.starGraph_adj.1 hab
    obtain ⟨h1, rfl | rfl⟩ := hab
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h1.symm
      rw [hφ0, hφs]; exact hg j
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h1
      rw [hφ0, hφs]; exact (hg j).symm
  · intro a b hab
    change φ a = φ b at hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j => rw [hφ0, hφs] at hab; exact absurd (hg j) (by rw [← hab]; exact G.loopless.irrefl _)
    | succ i =>
      induction b using Fin.cases with
      | zero => rw [hφ0, hφs] at hab; exact absurd (hg i) (by rw [hab]; exact G.loopless.irrefl _)
      | succ j =>
        rw [hφs, hφs] at hab
        rw [g.symm.injective (Subtype.ext hab)]

theorem rho_bl {n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) : ENNReal.ofReal ((r - 1 : ℕ) : ℝ) ≤ rho (bl n r 1) := by
  refine le_rho (x := fun v => if v.val < r then 1 else 0) ⟨?_, fun u => ?_⟩ (by positivity)
  · intro q
    have := congrFun q ⟨0, by omega⟩
    simp at this; omega
  · by_cases hu : u.val < r
    · have h1 : (bl n r 1).neighborFinset u = (Finset.univ.filter fun v : Fin n => v.val < r).erase u := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, bl_adj, one_mul, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, b, c, d⟩; exact ⟨a.symm, c⟩
        · rintro ⟨a, b⟩; exact ⟨a.symm, hu, b, by rw [Nat.div_eq_of_lt hu, Nat.div_eq_of_lt b]⟩
      have h2 : (Finset.univ.filter fun v : Fin n => v.val < r).card = r := by
        rw [Fin.card_filter_val_lt]; omega
      rw [h1, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)), Finset.sum_const,
        Finset.card_erase_of_mem (by simp [hu]), h2]
      · simp [hu]
      · intro v hv
        have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hv)).2
        simp [this]
    · have h1 : (bl n r 1).neighborFinset u = ∅ := by
        ext v
        simp [bl_adj, hu]
      simp [h1, hu]

theorem neg {F : Family} {r : ℕ} (hr : 2 ≤ r) (hs : OMA.S_arxiv_2508_12070_c2.star r ∈ F) (h : ∀ H ∈ F, H.2.Connected ∧ r + 1 ≤ H.1)
    (n : ℕ) (hn : 2 * r ≤ n) : ¬ SPEX n F ⊆ EX n F := by
  intro hsub
  have h1 : bl n r 1 ∈ SPEX n F :=
    ⟨bl_free hr h, fun G' hG' => (rho_le_deg (star_deg (hG' _ hs))).trans (rho_bl hr (by omega))⟩
  have h2 := (hsub h1).2 (bl n r 2) (bl_free hr h)
  rw [size_eq, size_eq] at h2
  refine absurd h2 (not_le.2 (Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.2 ?_)))
  refine lt_of_le_of_ne ?_ ?_
  · intro x y hxy
    exact ⟨hxy.1, by have := hxy.2.1; omega, by have := hxy.2.2.1; omega, hxy.2.2.2⟩
  · intro q
    have h3 : (bl n r 2).Adj ⟨r, by omega⟩ ⟨r + 1, by omega⟩ := by
      refine ⟨by simp, by simp; omega, by simp; omega, ?_⟩
      change r / r = (r + 1) / r
      rw [Nat.div_self (by omega), Nat.add_div_left 1 (by omega), Nat.div_eq_of_lt (by omega)]
    rw [← q] at h3
    have := h3.2.1
    simp at this

end OMAProof.S_arxiv_2508_12070_c2

open OMAProof.S_arxiv_2508_12070_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_12070_c2.main :=
  ⟨fun _ h h2 => ⟨⟨0, fun n _ => (pos h h2 n).subset⟩, pos h h2⟩,
    fun _ r hr hs h => ⟨fun ⟨n₀, h0⟩ => neg hr hs h (max n₀ (2 * r)) (le_max_right _ _) (h0 _ (le_max_left _ _)),
      fun n hn => neg hr hs h n hn⟩⟩
