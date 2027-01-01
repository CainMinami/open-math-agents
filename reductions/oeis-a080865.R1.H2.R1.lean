import OMAReductions.R_oeis_a080865_R1

/-!
# Counting Tammes symmetries with two or three anchors

-- Credit: @djinyus
-- Source: https://oeis.org/A080865 (Hugo Pfoertner)

The sum of the packing vectors supplies a fixed direction when nonzero.
Complete it to a spanning family using at most two labels, or use three
labels when centered. A symmetry is determined by the images of those
labels. Candidate images need only preserve the small Gram matrix and
realize each point's scalar products against the anchors. The lemma
recover_gram explains why these local tests recover the entire matrix.
-/

namespace OMA.R_oeis_a080865_R1_H2_R1
open OMA.S_oeis_a080865 Finset

variable {n : ℕ}

theorem anchors (x : Fin n → Space) (c : Space) :
    ∃ A : Finset (Fin n), A.card ≤ 3 ∧ (c ≠ 0 → A.card ≤ 2) ∧
      ∀ u, x u ∈ Submodule.span ℝ (Set.range
        (fun i : Option A => i.elim c (fun j => x j.val))) := by
  classical
  let f : Option (Fin n) → Space := fun i => i.elim c x
  let s : Set (Option (Fin n)) := if c = 0 then ∅ else {none}
  have ind : LinearIndepOn ℝ f s := by
    unfold s
    split
    · exact linearIndepOn_empty _ _
    · exact (linearIndepOn_singleton_iff ℝ).mpr (show c ≠ 0 by assumption)
  obtain ⟨b,_,sub,span,hb⟩ := exists_linearIndepOn_extension ind (Set.subset_univ _)
  have size : b.toFinset.card ≤ 3 := by
    have li : LinearIndependent ℝ (fun i : b => f i.val) := hb
    simpa [Space] using li.fintype_card_le_finrank
  let A := univ.filter fun i : Fin n => some i ∈ b
  let B := A.image some
  have eq : B.card = A.card := card_image_of_injective _ (Option.some_injective _)
  have inc : B ⊆ b.toFinset := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact Set.mem_toFinset.mpr (mem_filter.mp hj).2
  refine ⟨A,by rw [← eq]; exact (card_le_card inc).trans size,?_,?_⟩
  · intro hc
    have hn : none ∈ b.toFinset := Set.mem_toFinset.mpr (sub (by simp [s,hc]))
    have small : insert none B ⊆ b.toFinset := insert_subset hn inc
    have le := (card_le_card small).trans size
    rw [card_insert_of_notMem (by simp [B]),eq] at le
    omega
  · intro u
    apply Submodule.span_mono _ (span (show x u ∈ f '' Set.univ from
      ⟨some u,Set.mem_univ _,rfl⟩))
    rintro _ ⟨i,hi,rfl⟩
    cases i with
    | none => exact ⟨none,rfl⟩
    | some j => exact ⟨some ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩

private theorem fixed_sum (x : Fin n → Space) (σ : Equiv.Perm (Fin n))
    (h : ∀ a b, inner ℝ (x (σ a)) (x (σ b)) = inner ℝ (x a) (x b)) (a : Fin n) :
    inner ℝ (∑ i, x i) (x (σ a)) = inner ℝ (∑ i, x i) (x a) := by
  rw [sum_inner,sum_inner]
  exact ((Equiv.sum_comp σ (fun i => inner ℝ (x i) (x (σ a)))).symm).trans
    (sum_congr rfl fun i _ => h i a)

private theorem separate {ι : Type} [Fintype ι] (f : ι → Space) (u v : Space)
    (hu : u ∈ Submodule.span ℝ (Set.range f))
    (h : ∀ i, inner ℝ (f i) u = inner ℝ (f i) v) :
    inner ℝ u u = inner ℝ u v := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  calc
    _ = inner ℝ (∑ i, c i • f i) u := by rw [hc]
    _ = inner ℝ (∑ i, c i • f i) v := by simp only [sum_inner,real_inner_smul_left,h]
    _ = _ := by rw [hc]

/-- A spanning list of anchor vectors, even a redundant one, suffices.
The pointwise matching of scalar products need not assume injectivity. -/
theorem recover_gram {ι : Type} [Fintype ι] (f g : ι → Space)
    (x y : Fin n → Space) (sp : ∀ a, x a ∈ Submodule.span ℝ (Set.range f))
    (norms : ∀ a, inner ℝ (y a) (y a) = inner ℝ (x a) (x a))
    (small : ∀ i j, inner ℝ (g i) (g j) = inner ℝ (f i) (f j))
    (cross : ∀ a i, inner ℝ (g i) (y a) = inner ℝ (f i) (x a)) :
    ∀ a b, inner ℝ (y a) (y b) = inner ℝ (x a) (x b) := by
  intro a b
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (sp a)
  let z := ∑ i, c i • g i
  have dot (u) : inner ℝ z (y u) = inner ℝ (x a) (x u) := by
    conv => rhs; lhs; rw [← hc]
    simp only [z,sum_inner,real_inner_smul_left,cross]
  have self : inner ℝ z z = inner ℝ (x a) (x a) := by
    rw [← hc]
    simp only [z,sum_inner,real_inner_smul_left,inner_sum,real_inner_smul_right,small]
  have eq : z = y a := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm z (y a),
      self,dot,norms]
    ring
  exact eq ▸ dot b

/-- Every passing placement extends to a genuine Gram symmetry. -/
theorem extend_placement (x : Fin n → Space) (t : ℝ) (ht : t < 1)
    (hx : ∀ a, inner ℝ (x a) (x a) = 1)
    (cap : ∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t)
    (A : Finset (Fin n)) (p : A → Fin n) :
    let c := ∑ i, x i
    let f := fun j : Option A => j.elim c (fun u => x u.val)
    let g := fun j : Option A => j.elim c (fun u => x (p u))
    (∀ u, x u ∈ Submodule.span ℝ (Set.range f)) →
    (∀ i j, inner ℝ (g i) (g j) = inner ℝ (f i) (f j)) →
    (∀ u, ∃ v, ∀ j, inner ℝ (g j) (x v) = inner ℝ (f j) (x u)) →
    ∃ σ : Equiv.Perm (Fin n), (∀ u : A, σ u.val = p u) ∧
      ∀ a b, inner ℝ (x (σ a)) (x (σ b)) = inner ℝ (x a) (x b) := by
  intro c f g sp small matchesAll
  choose v hv using matchesAll
  have gram := recover_gram f g x (fun u => x (v u)) sp (by intro u; rw [hx,hx]) small hv
  have inj : Function.Injective v := by
    intro a b eq
    by_contra ne
    have e : inner ℝ (x (v a)) (x (v b)) = inner ℝ (x a) (x b) := gram a b
    rw [eq,hx] at e
    linarith [cap a b ne]
  refine ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp inj),?_,gram⟩
  intro u
  change v u.val = p u
  by_contra ne
  have h : inner ℝ (x (p u)) (x (v u.val)) = inner ℝ (x u.val) (x u.val) := hv _ (some u)
  linarith [hx u.val,cap _ _ (Ne.symm ne)]

private theorem placements {r : ℕ} (x : Fin n → Space) (t : ℝ) (ht : t < 1)
    (hx : ∀ a, inner ℝ (x a) (x a) = 1)
    (cap : ∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t)
    (σ : Fin r ↪ Equiv.Perm (Fin n))
    (gram : ∀ k a b, inner ℝ (x (σ k a)) (x (σ k b)) = inner ℝ (x a) (x b))
    (A : Finset (Fin n)) :
    let c := ∑ i, x i
    let f := fun i : Option A => i.elim c (fun j => x j.val)
    (∀ u, x u ∈ Submodule.span ℝ (Set.range f)) →
      ∃ p : Fin r ↪ (A → Fin n), ∀ k,
        let g := fun i : Option A => i.elim c (fun j => x (p k j))
        (∀ i j, inner ℝ (g i) (g j) = inner ℝ (f i) (f j)) ∧
        ∀ u, ∃ v, ∀ i, inner ℝ (g i) (x v) = inner ℝ (f i) (x u) := by
  intro c f sp
  let P (k : Fin r) (j : A) := σ k j.val
  let G (k : Fin r) (i : Option A) := i.elim c (fun j => x (P k j))
  have cross (k : Fin r) (u : Fin n) (i : Option A) :
      inner ℝ (G k i) (x (σ k u)) = inner ℝ (f i) (x u) := by
    cases i with
    | none => exact fixed_sum x (σ k) (gram k) u
    | some j => exact gram k _ _
  have inj : Function.Injective P := by
    intro k l eq
    apply σ.injective
    ext u : 1
    let v := (σ l).symm (σ k u)
    have hv : σ l v = σ k u := (σ l).apply_symm_apply _
    have same : ∀ i, inner ℝ (f i) (x u) = inner ℝ (f i) (x v) := by
      intro i
      rw [← cross k u i,← cross l v i,hv]
      unfold G
      rw [eq]
    have h := separate f (x u) (x v) (sp u) same
    have uv : u = v := by
      by_contra ne
      linarith [hx u,cap _ _ ne]
    exact hv.symm.trans (congrArg (σ l) uv.symm)
  refine ⟨⟨P,inj⟩,?_⟩
  intro k g
  refine ⟨?_,fun u => ⟨σ k u,cross k u⟩⟩
  intro i j
  change inner ℝ (G k i) (G k j) = inner ℝ (f i) (f j)
  cases j with
  | some a => exact cross k a.val i
  | none =>
    rw [real_inner_comm (G k none),real_inner_comm (f none)]
    cases i with
    | some a => exact cross k a.val none
    | none => rfl

/-- Centered packings require at most three anchor labels. -/
def H1 : Prop :=
  ∀ i : Fin orders.length, let n := 15 + i.val
    ∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin n → Space,
    (∀ a, inner ℝ (x a) (x a) = 1) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    let c := ∑ j, x j
    c = 0 →
    ∀ A : Finset (Fin n), A.card ≤ 3 →
    let f := fun j : Option A => j.elim c (fun u => x u.val)
    (∀ u, x u ∈ Submodule.span ℝ (Set.range f)) →
    (∃ p : Fin (orders.get i + 1) ↪ (A → Fin n), ∀ k,
      let g := fun j : Option A => j.elim c (fun u => x (p k u))
      (∀ a b, inner ℝ (g a) (g b) = inner ℝ (f a) (f b)) ∧
      ∀ u, ∃ v, ∀ j, inner ℝ (g j) (x v) = inner ℝ (f j) (x u)) →
    ∃ y : Fin n → Space, (∀ a, inner ℝ (y a) (y a) = 1) ∧
      ∀ a b, a ≠ b → inner ℝ (y a) (y b) < t

/-- Otherwise the vector sum leaves at most two labels to place. -/
def H2 : Prop :=
  ∀ i : Fin orders.length, let n := 15 + i.val
    ∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin n → Space,
    (∀ a, inner ℝ (x a) (x a) = 1) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    let c := ∑ j, x j
    c ≠ 0 →
    ∀ A : Finset (Fin n), A.card ≤ 2 →
    let f := fun j : Option A => j.elim c (fun u => x u.val)
    (∀ u, x u ∈ Submodule.span ℝ (Set.range f)) →
    (∃ p : Fin (orders.get i + 1) ↪ (A → Fin n), ∀ k,
      let g := fun j : Option A => j.elim c (fun u => x (p k u))
      (∀ a b, inner ℝ (g a) (g b) = inner ℝ (f a) (f b)) ∧
      ∀ u, ∃ v, ∀ j, inner ℝ (g j) (x v) = inner ℝ (f j) (x u)) →
    ∃ y : Fin n → Space, (∀ a, inner ℝ (y a) (y a) = 1) ∧
      ∀ a b, a ≠ b → inner ℝ (y a) (y b) < t

theorem main : H1 → H2 → OMA.R_oeis_a080865_R1.H2 := by
  intro centered other i n t ht ht1 x hx cap σ gram
  obtain ⟨A,three,two,sp⟩ := anchors x (∑ j, x j)
  have pl := placements x t ht1 hx cap σ gram A sp
  by_cases hc : (∑ j, x j) = 0
  · exact centered i t ht ht1 x hx cap hc A three sp pl
  · exact other i t ht ht1 x hx cap hc A (two hc) sp pl

end OMA.R_oeis_a080865_R1_H2_R1
