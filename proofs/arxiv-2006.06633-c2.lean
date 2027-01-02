import OMAStatements.S_arxiv_2006_06633_c2
import Mathlib

namespace TwoDist
open Filter Topology OMA.S_arxiv_2006_06633_c2
open scoped Classical in
noncomputable def SS {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j, if G.Adj i j then v j else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped Classical in
def IsGram {m : ℕ} (β : ℝ) (G : SimpleGraph (Fin m)) (y : Fin m → V) : Prop :=
  ∀ i j, inner ℝ (y i) (y j) = (if i = j then 1 else 0) + β * (if G.Adj i j then 1 else 0)

lemma inner_sum_eq {m : ℕ} {β : ℝ} {G : SimpleGraph (Fin m)} {y : Fin m → V} (h : IsGram β G y)
    (v : Fin m → ℝ) (i : Fin m) : inner ℝ (y i) (∑ j, v j • y j) = v i + β * SS G v i := by
  classical
  rw [inner_sum]
  simp only [inner_smul_right, h i, mul_add, Finset.sum_add_distrib, SS, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

lemma norm_sum_sq {m : ℕ} {β : ℝ} {G : SimpleGraph (Fin m)} {y : Fin m → V} (h : IsGram β G y)
    (v : Fin m → ℝ) : ‖∑ j, v j • y j‖ ^ 2 = ∑ i, v i * (v i + β * SS G v i) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum_eq h]; simp

lemma sum_sq_pos {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < ∑ i, v i * v i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩

lemma eig_le {m : ℕ} {β : ℝ} (hβ : β < 0) {G : SimpleGraph (Fin m)} {y : Fin m → V}
    (h : IsGram β G y) {μ : ℝ} (hμ : μ ∈ eigenvalueSet G) : μ ≤ -1 / β := by
  obtain ⟨v, hv, he⟩ := hμ
  have h1 := norm_sum_sq h v
  have h2 : ∑ i, v i * (v i + β * SS G v i) = (1 + β * μ) * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : SS G v i = μ * v i := he i
    rw [this]; ring
  have h3 := sum_sq_pos hv
  have h4 : 0 ≤ (1 + β * μ) * ∑ i, v i * v i := by rw [← h2, ← h1]; positivity
  have h5 : 0 ≤ 1 + β * μ := nonneg_of_mul_nonneg_left h4 h3
  rw [le_div_iff_of_neg hβ]; linarith

/-- a relation among the vectors stays a relation after taking absolute values -/
lemma abs_rel {m : ℕ} {β : ℝ} (hβ : β < 0) {G : SimpleGraph (Fin m)} {y : Fin m → V}
    (h : IsGram β G y) {v : Fin m → ℝ} (hv : ∑ j, v j • y j = 0) (i : Fin m) :
    |v i| + β * SS G (fun j => |v j|) i = 0 := by
  classical
  have h0 : ∑ j, |v j| • y j = 0 := by
    have h1 := norm_sum_sq h v
    have h2 := norm_sum_sq h (fun j => |v j|)
    rw [hv] at h1
    have h3 : ∑ i, |v i| * (|v i| + β * SS G (fun j => |v j|) i) ≤ ∑ i, v i * (v i + β * SS G v i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_add, mul_add, abs_mul_abs_self]
      simp only [SS, Finset.mul_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      split_ifs
      · have : v i * v j ≤ |v i| * |v j| := by rw [← abs_mul]; exact le_abs_self _
        nlinarith
      · simp
    have h4 : ‖∑ j, |v j| • y j‖ ^ 2 ≤ 0 := by rw [h2]; refine h3.trans ?_; rw [← h1]; simp
    have h5 : ‖∑ j, |v j| • y j‖ = 0 := by
      have := sq_nonneg ‖∑ j, |v j| • y j‖
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
    exact norm_eq_zero.1 h5
  have := inner_sum_eq h (fun j => |v j|) i
  rw [h0, inner_zero_right] at this
  exact this.symm

lemma zero_adj {m : ℕ} {β : ℝ} (hβ : β < 0) {G : SimpleGraph (Fin m)} {y : Fin m → V}
    (h : IsGram β G y) {v : Fin m → ℝ} (hv : ∑ j, v j • y j = 0) {i j : Fin m} (hij : G.Adj i j)
    (hi : v i = 0) : v j = 0 := by
  classical
  have h1 := abs_rel hβ h hv i
  rw [hi, abs_zero, zero_add] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left hβ.ne
  unfold SS at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs; exact abs_nonneg _; exact le_rfl)).1 h2
    j (Finset.mem_univ j)
  rw [if_pos hij] at h3
  exact abs_eq_zero.1 h3

lemma zero_reach {m : ℕ} {β : ℝ} (hβ : β < 0) {G : SimpleGraph (Fin m)} {y : Fin m → V}
    (h : IsGram β G y) {v : Fin m → ℝ} (hv : ∑ j, v j • y j = 0) {i j : Fin m} (hij : G.Reachable i j)
    (hi : v i = 0) : v j = 0 := by
  obtain ⟨w⟩ := hij
  induction w with
  | nil => exact hi
  | cons hadj _ ih => exact ih (zero_adj hβ h hv hadj hi)

open scoped Classical in
noncomputable def comp {m : ℕ} (G : SimpleGraph (Fin m)) (c : G.ConnectedComponent) : Finset (Fin m) :=
  Finset.univ.filter fun j => G.connectedComponentMk j = c

/-- a component carrying a relation yields a graph with largest eigenvalue exactly `-1/β` -/
lemma comp_order {m : ℕ} {β : ℝ} (hβ : β < 0) {G : SimpleGraph (Fin m)} {y : Fin m → V}
    (h : IsGram β G y) {v : Fin m → ℝ} (hv : ∑ j, v j • y j = 0) {i0 : Fin m} (hi0 : v i0 ≠ 0) :
    (comp G (G.connectedComponentMk i0)).card ∈ orders (-1 / β) := by
  classical
  set F := comp G (G.connectedComponentMk i0) with hF
  have hmem : ∀ j, j ∈ F ↔ G.connectedComponentMk j = G.connectedComponentMk i0 := by
    intro j; simp [hF, comp]
  let e : Fin F.card ≃ F := F.equivFin.symm
  let f : Fin F.card → Fin m := fun a => (e a).1
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let H : SimpleGraph (Fin F.card) := G.comap f
  have hgram : IsGram β H (fun a => y (f a)) := by
    intro a b
    rw [h (f a) (f b)]
    simp only [hf.eq_iff, H, SimpleGraph.comap_adj]
  refine ⟨H, ⟨fun a => |v (f a)|, ?_, fun a => ?_⟩, fun μ hμ => eig_le hβ hgram hμ⟩
  · intro h0
    have := congrFun h0 (e.symm ⟨i0, (hmem i0).2 rfl⟩)
    simp [f, hi0] at this
  · have h1 := abs_rel hβ h hv (f a)
    have h2 : ∑ b, (if H.Adj a b then |v (f b)| else 0) = SS G (fun j => |v j|) (f a) := by
      unfold SS
      have e1 : ∑ b, (if H.Adj a b then |v (f b)| else 0)
          = ∑ c : F, if G.Adj (f a) c.1 then |v c.1| else 0 :=
        Equiv.sum_comp e (fun c : F => if G.Adj (f a) c.1 then |v c.1| else 0)
      rw [e1, Finset.sum_coe_sort F (fun j => if G.Adj (f a) j then |v j| else 0)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => if_neg fun hadj => hj ?_
      rw [hmem, ← (hmem (f a)).1 (e a).2]
      exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
    have h3 : ∑ b, (if H.Adj a b then |v (f b)| else 0) = -1 / β * |v (f a)| := by
      rw [h2]
      have : SS G (fun j => |v j|) (f a) = -|v (f a)| / β := by
        rw [eq_div_iff hβ.ne]; linarith
      rw [this]; ring
    convert h3

open scoped Classical in
/-- Upper bound: `r` components of order in `orders` account for all relations. -/
lemma upper {m d : ℕ} {β : ℝ} (hβ : β < 0) {G : SimpleGraph (Fin m)}
    {y : Fin m → EuclideanSpace ℝ (Fin d)} (h : IsGram β G y) :
    ∃ r, m ≤ d + r ∧ (r ≠ 0 → (orders (-1 / β)).Nonempty) ∧
      ∀ k, (∀ a ∈ orders (-1 / β), k ≤ a) → k * r ≤ m := by
  let Φ : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Fintype.linearCombination ℝ y
  have hΦ : ∀ v, v ∈ LinearMap.ker Φ ↔ ∑ j, v j • y j = 0 := by
    intro v; simp [Φ, Fintype.linearCombination_apply]
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let R : Finset G.ConnectedComponent := Finset.univ.filter fun c =>
    ∃ v : Fin m → ℝ, ∑ j, v j • y j = 0 ∧ v c.out ≠ 0
  have hord : ∀ c ∈ R, (comp G c).card ∈ orders (-1 / β) := by
    intro c hc
    obtain ⟨v, hv, hne⟩ := (Finset.mem_filter.1 hc).2
    have := comp_order hβ h hv hne
    have e : G.connectedComponentMk c.out = c := Quot.out_eq c
    rwa [e] at this
  refine ⟨R.card, ?_, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 : Module.finrank ℝ (LinearMap.range Φ) ≤ d := by
      have := Submodule.finrank_le (LinearMap.range Φ)
      simpa using this
    let ev : LinearMap.ker Φ →ₗ[ℝ] (R → ℝ) :=
      { toFun := fun v c => v.1 c.1.out
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv0
      have hv := (hΦ v.1).1 v.2
      ext i
      show v.1 i = 0
      by_contra hi
      set c := G.connectedComponentMk i with hc
      have hreach : G.Reachable c.out i := SimpleGraph.ConnectedComponent.exact (Quot.out_eq c)
      have hne : v.1 c.out ≠ 0 := fun h0 => hi (zero_reach hβ h hv hreach h0)
      have hcR : c ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, v.1, hv, hne⟩
      exact hne (congrFun hv0 ⟨c, hcR⟩)
    have h3 := LinearMap.finrank_le_finrank_of_injective hinj
    simp at h3 h1
    omega
  · intro hr
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hr)
    exact ⟨_, hord c hc⟩
  · intro k hk
    have h1 : ∑ c ∈ R, k ≤ ∑ c ∈ R, (comp G c).card := Finset.sum_le_sum fun c hc => hk _ (hord c hc)
    have h2 : ∑ c ∈ R, (comp G c).card ≤ ∑ c : G.ConnectedComponent, (comp G c).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3 : ∑ c : G.ConnectedComponent, (comp G c).card = m := by
      have := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      simpa [comp] using this.symm
    rw [Finset.sum_const, smul_eq_mul] at h1
    rw [mul_comm]; omega

lemma two_le {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : k ∈ orders lam) : 2 ≤ k := by
  obtain ⟨G, ⟨v, hv, he⟩, _⟩ := hk
  by_contra hlt
  have hs : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 (by omega)
  apply hv
  ext i
  have := he i
  rw [Finset.sum_eq_zero (fun j _ => if_neg (by rw [Subsingleton.elim i j]; exact G.loopless.irrefl j))] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hl.ne'

lemma exists_iso {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (h : Module.finrank ℝ U ≤ Module.finrank ℝ W) : Nonempty (U →ₗᵢ[ℝ] W) := by
  let b := stdOrthonormalBasis ℝ U
  let b' := stdOrthonormalBasis ℝ W
  let L : U →ₗ[ℝ] W := b.toBasis.constr ℝ (fun i => b' (Fin.castLE h i))
  refine ⟨L.isometryOfOrthonormal (v := b.toBasis) (by simpa using b.orthonormal) ?_⟩
  have : L ∘ b.toBasis = b' ∘ Fin.castLE h := by
    ext i; simp [L, Module.Basis.constr_basis]
  rw [this]
  exact b'.orthonormal.comp _ (Fin.castLE_injective h)

/-- a graph of order `k` with largest eigenvalue `-1/β` is realised in dimension `k - 1` -/
lemma realise {k : ℕ} {β : ℝ} (hβ : β < 0) (hk : k ∈ orders (-1 / β)) :
    ∃ (G : SimpleGraph (Fin k)) (y : Fin k → EuclideanSpace ℝ (Fin (k - 1))), IsGram β G y := by
  classical
  obtain ⟨G, ⟨v, hv, he⟩, hmax⟩ := hk
  let M : Matrix (Fin k) (Fin k) ℝ :=
    fun i j => (if i = j then 1 else 0) + β * (if G.Adj i j then 1 else 0)
  have hMv : ∀ w i, M.mulVec w i = w i + β * SS G w i := by
    intro w i
    simp only [Matrix.mulVec, dotProduct, M, add_mul, Finset.sum_add_distrib, SS, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hH : M.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    show star (M j i) = M i j
    simp only [M, star_trivial, G.adj_comm j i, eq_comm (a := j) (b := i)]
  have hpsd : M.PosSemidef := by
    rw [hH.posSemidef_iff_eigenvalues_nonneg]
    intro j
    have h1 := hH.mulVec_eigenvectorBasis j
    set w : Fin k → ℝ := (hH.eigenvectorBasis j).ofLp with hw
    have hw0 : w ≠ 0 := by
      intro h0
      have := (hH.eigenvectorBasis.orthonormal).ne_zero j
      apply this
      ext i; exact congrFun h0 i
    have h2 : (hH.eigenvalues j - 1) / β ∈ eigenvalueSet G := by
      refine ⟨w, hw0, fun i => ?_⟩
      have h3 := congrFun h1 i
      rw [hMv] at h3
      have h4 : SS G w i = (hH.eigenvalues j - 1) / β * w i := by
        have : hH.eigenvalues j * w i = w i + β * SS G w i := by rw [h3]; simp
        rw [div_mul_eq_mul_div, eq_div_iff hβ.ne]; linarith
      exact h4
    have h5 := hmax h2
    rw [div_le_div_right_of_neg hβ] at h5
    show 0 ≤ hH.eigenvalues j
    linarith
  obtain ⟨m, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hpsd
  let z : Fin k → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 fun l => u l i
  have hz : IsGram β G z := by
    intro i j
    have h1 : M i j = ∑ l, u l i * u l j := by
      rw [hu]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    have h2 : inner ℝ (z i) (z j) = ∑ l, u l i * u l j := by
      simp [z, PiLp.inner_apply, mul_comm]
    rw [h2, ← h1]
  have hdep : ¬ LinearIndependent ℝ z := by
    intro hli
    apply hv
    have h1 := norm_sum_sq hz v
    have h2 : ∑ i, v i * (v i + β * SS G v i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : SS G v i = -1 / β * v i := he i
      have hb : β * (-1 / β) = -1 := mul_div_cancel₀ _ hβ.ne
      rw [this, ← mul_assoc, hb]; ring
    rw [h2] at h1
    have h3 : ∑ j, v j • z j = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    ext i
    exact Fintype.linearIndependent_iff.1 hli v h3 i
  rw [linearIndependent_iff_card_le_finrank_span] at hdep
  simp only [Fintype.card_fin, not_le] at hdep
  obtain ⟨L⟩ := exists_iso (U := Submodule.span ℝ (Set.range z)) (W := EuclideanSpace ℝ (Fin (k - 1)))
    (by rw [finrank_euclideanSpace_fin]; unfold Set.finrank at hdep; omega)
  refine ⟨G, fun i => L ⟨z i, Submodule.subset_span ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [L.inner_map_map, Submodule.coe_inner]
  exact hz i j

lemma orth_code (β : ℝ) (d : ℕ) : ∃ x : Fin d → EuclideanSpace ℝ (Fin d), IsCode 0 β x := by
  refine ⟨fun i => EuclideanSpace.single i 1, fun i => by simp, fun i j hij => Or.inl ?_⟩
  simp [EuclideanSpace.inner_single_left, hij]

lemma lower {k : ℕ} {β : ℝ} (hβ : β < 0) (hk : k ∈ orders (-1 / β)) (h2 : 2 ≤ k) (d : ℕ) :
    ∃ x : Fin (d + d / (k - 1)) → EuclideanSpace ℝ (Fin d), IsCode 0 β x := by
  classical
  obtain ⟨G, y, hy⟩ := realise hβ hk
  set q := d / (k - 1) with hq
  set r := d % (k - 1) with hr
  have hdm : (k - 1) * q + r = d := Nat.div_add_mod d (k - 1)
  let I := (Fin q × Fin k) ⊕ Fin r
  let J := (Fin q × Fin (k - 1)) ⊕ Fin r
  have hI : Fintype.card I = d + q := by
    simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : k = (k - 1) + 1 := by omega
    calc q * k + r = q * ((k - 1) + 1) + r := by rw [← this]
      _ = ((k - 1) * q + r) + q := by ring
      _ = d + q := by rw [hdm]
  have hJ : Fintype.card J = d := by
    simp only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm]; exact hdm
  have hsum : ∀ F : J → ℝ, ∑ j, F j = ∑ a, ∑ b, F (Sum.inl (a, b)) + ∑ c, F (Sum.inr c) := by
    intro F
    exact (Fintype.sum_sum_type F).trans (by rw [Fintype.sum_prod_type])
  let z : I → EuclideanSpace ℝ J := fun i => WithLp.toLp 2 (match i with
    | Sum.inl (a, i) => fun j => match j with
      | Sum.inl (a', b) => if a = a' then y i b else 0
      | Sum.inr _ => 0
    | Sum.inr c => fun j => match j with
      | Sum.inl _ => 0
      | Sum.inr c' => if c = c' then 1 else 0)
  have h11 : ∀ a i a' i', inner ℝ (z (Sum.inl (a, i))) (z (Sum.inl (a', i')))
      = if a = a' then inner ℝ (y i) (y i') else 0 := by
    intro a i a' i'
    rw [PiLp.inner_apply, hsum]
    simp only [z]
    by_cases haa : a = a'
    · subst haa
      rw [if_pos rfl]
      rw [Finset.sum_eq_single a]
      · simp [PiLp.inner_apply]
      · intro b _ hb; simp [hb.symm]
      · simp
    · rw [if_neg haa]
      rw [show ∑ c : Fin r, inner ℝ (0:ℝ) (0:ℝ) = 0 by simp, add_zero]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : a = b
      · have : a' ≠ b := fun h => haa (h1.trans h.symm)
        simp [this]
      · simp [h1]
  have h12 : ∀ a i c, inner ℝ (z (Sum.inl (a, i))) (z (Sum.inr c)) = 0 := by
    intro a i c; rw [PiLp.inner_apply, hsum]; simp [z]
  have h21 : ∀ a i c, inner ℝ (z (Sum.inr c)) (z (Sum.inl (a, i))) = 0 := by
    intro a i c; rw [real_inner_comm]; exact h12 a i c
  have h22 : ∀ c c', inner ℝ (z (Sum.inr c)) (z (Sum.inr c')) = if c = c' then 1 else 0 := by
    intro c c'
    rw [PiLp.inner_apply, hsum]; simp [z, eq_comm]
  have hyy : ∀ i, inner ℝ (y i) (y i) = 1 := by intro i; rw [hy i i]; simp
  obtain ⟨L⟩ := exists_iso (U := EuclideanSpace ℝ J) (W := EuclideanSpace ℝ (Fin d))
    (by rw [finrank_euclideanSpace, finrank_euclideanSpace_fin, hJ])
  let e : Fin (d + q) ≃ I := (Fintype.equivFinOfCardEq hI).symm
  refine ⟨fun i => L (z (e i)), fun i => ?_, fun i j hij => ?_⟩
  · rw [L.norm_map]
    have : inner ℝ (z (e i)) (z (e i)) = 1 := by
      rcases e i with ⟨a, i⟩ | c
      · rw [h11, if_pos rfl, hyy]
      · rw [h22, if_pos rfl]
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (z (e i))]
  · rw [L.inner_map_map]
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    generalize e i = s at hne
    generalize e j = t at hne
    rcases s with ⟨a, i⟩ | c <;> rcases t with ⟨a', i'⟩ | c'
    · rw [h11]
      split_ifs with h
      · subst h
        have : i ≠ i' := fun h => hne (by rw [h])
        rw [hy i i', if_neg this]
        split_ifs
        · right; ring
        · left; ring
      · left; rfl
    · left; exact h12 _ _ _
    · left; exact h21 _ _ _
    · left; rw [h22, if_neg]; intro h; exact hne (by rw [h])

lemma code_gram {d n : ℕ} {β : ℝ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (h : IsCode 0 β x) (hβ : β < 0) :
    ∃ G : SimpleGraph (Fin n), IsGram β G x := by
  classical
  refine ⟨{ Adj := fun i j => i ≠ j ∧ inner ℝ (x i) (x j) = β
            symm := ⟨fun i j hij => ⟨hij.1.symm, by rw [real_inner_comm]; exact hij.2⟩⟩
            loopless := ⟨fun i hi => hi.1 rfl⟩ }, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; simp [h.1 i]
  · simp only [hij, if_false, ne_eq, not_false_eq_true, true_and]
    rcases h.2 i j hij with h1 | h1
    · rw [h1, if_neg hβ.ne']; ring
    · rw [h1, if_pos rfl]; ring

lemma tend (k : ℕ) (h2 : 2 ≤ k) :
    Tendsto (fun d : ℕ => ((d + d / (k - 1) : ℕ) : ℝ) / d) atTop (𝓝 ((k : ℝ) / (k - 1))) := by
  have hk : (0:ℝ) < k - 1 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast h2
    linarith
  have hc : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hlim : Tendsto (fun d : ℕ => (k : ℝ) / (k - 1) - 1 / (d : ℝ)) atTop (𝓝 ((k : ℝ) / (k - 1))) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ) / (k - 1))).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have h1 : (d:ℝ) < (k - 1) * ((d / (k - 1) : ℕ) + 1) := by
      rw [← hc]; exact_mod_cast Nat.lt_mul_div_succ d (show 0 < k - 1 by omega)
    have h3 : (d:ℝ) / (k - 1) ≤ (d / (k - 1) : ℕ) + 1 := by
      rw [div_le_iff₀ hk]; linarith
    have h4 : (k:ℝ) / (k - 1) = 1 + 1 / (k - 1) := by field_simp; ring
    rw [h4, le_div_iff₀ hd']; push_cast
    have h5 : (1 + 1 / ((k:ℝ) - 1) - 1 / d) * d = d + d / (k - 1) - 1 := by field_simp
    rw [h5]; linarith
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have h1 : (k - 1) * ((d / (k - 1) : ℕ) : ℝ) ≤ d := by
      rw [← hc]; exact_mod_cast Nat.mul_div_le d (k - 1)
    have h3 : ((d / (k - 1) : ℕ) : ℝ) ≤ (d:ℝ) / (k - 1) := by
      rw [le_div_iff₀ hk]; linarith
    have h4 : (k:ℝ) / (k - 1) = 1 + 1 / (k - 1) := by field_simp; ring
    rw [h4, div_le_iff₀ hd']; push_cast
    have h5 : (1 + 1 / ((k:ℝ) - 1)) * d = d + d / (k - 1) := by field_simp
    rw [h5]; linarith

end TwoDist

open TwoDist OMA.S_arxiv_2006_06633_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_06633_c2.main := by
  intro β _ hβ
  have hl : 0 < -1 / β := div_pos_of_neg_of_neg (by norm_num) hβ
  constructor
  · intro k hk
    have h2 := two_le hl hk.1
    have hall : ∀ d, maxCode 0 β d = d + d / (k - 1) := by
      intro d
      refine IsGreatest.csSup_eq ⟨lower hβ hk.1 h2 d, ?_⟩
      rintro n ⟨x, hx⟩
      obtain ⟨G, hG⟩ := code_gram x hx hβ
      obtain ⟨r, h3, -, h4⟩ := upper hβ hG
      have h5 := h4 k (fun a ha => hk.2 ha)
      have h6 : r * (k - 1) ≤ d := by
        have : k * r = r * (k - 1) + r := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp; ring
        omega
      have := (Nat.le_div_iff_mul_le (show 0 < k - 1 by omega)).2 h6
      omega
    refine ⟨hall, ?_⟩
    simp only [hall]
    exact tend k h2
  · intro he
    have hall : ∀ d, maxCode 0 β d = d := by
      intro d
      refine IsGreatest.csSup_eq ⟨orth_code β d, ?_⟩
      rintro n ⟨x, hx⟩
      obtain ⟨G, hG⟩ := code_gram x hx hβ
      obtain ⟨r, h3, h4, -⟩ := upper hβ hG
      have : r = 0 := by
        by_contra hr
        exact (Set.not_nonempty_iff_eq_empty.2 he) (h4 hr)
      omega
    refine ⟨hall, ?_⟩
    simp only [hall]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [div_self hd']
