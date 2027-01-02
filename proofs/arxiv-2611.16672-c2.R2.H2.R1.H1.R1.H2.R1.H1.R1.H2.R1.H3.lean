import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Qwert-ly

/-!
# Definability of the displacement formula on a finite polyhedron

We establish closure of definable real-valued functions under the operations
in the displacement formula. Finite convex hulls are definable by existential
quantification over their barycentric coordinates.
-/

namespace OMA

open FirstOrder Set
open OMA.S_arxiv_2611_16672_c2

private abbrev DF {ι : Type} (f : (ι → ℝ) → ℝ) : Prop :=
  Set.DefinableFun (analyticLanguage true) (univ : Set ℝ) f

private abbrev DS {ι : Type} (s : Set (ι → ℝ)) : Prop :=
  (univ : Set ℝ).Definable (analyticLanguage true) s

variable {ι κ : Type} {f g : (ι → ℝ) → ℝ}

private theorem ds_congr {s t : Set (ι → ℝ)} (hs : DS s)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : DS t := by
  rw [← Set.ext h]
  exact hs

private theorem ds_and {p q : (ι → ℝ) → Prop}
    (hp : DS {x | p x}) (hq : DS {x | q x}) :
    DS {x | p x ∧ q x} :=
  Set.Definable.inter hp hq

private theorem ds_or {p q : (ι → ℝ) → Prop}
    (hp : DS {x | p x}) (hq : DS {x | q x}) :
    DS {x | p x ∨ q x} :=
  Set.Definable.union hp hq

private theorem ds_all [Finite κ] {p : (ι → ℝ) → κ → Prop}
    (h : ∀ i, DS {x | p x i}) : DS {x | ∀ i, p x i} := by
  have he : {x | ∀ i, p x i} = ⋂ i, {x | p x i} := by
    ext x
    simp
  rw [he]
  exact Set.definable_iInter_of_finite (f := fun i => {x | p x i}) h

private theorem df_const (a : ℝ) : DF (fun _ : ι → ℝ => a) :=
  Language.definableFun_const (analyticLanguage true) ι (mem_univ a)

private theorem df_proj (i : ι) : DF (fun x : ι → ℝ => x i) :=
  Set.DefinableFun.proj (analyticLanguage true)

private theorem df_pre [Finite ι] (u : ι → κ) (hf : DF f) :
    DF (fun x : κ → ℝ => f (x ∘ u)) :=
  Set.DefinableFun.comp (g := fun x : κ → ℝ => x ∘ u)
    (fun i => df_proj (u i)) hf

private theorem df_pair (hf : DF f) (hg : DF g) :
    Set.DefinableMap (analyticLanguage true) (univ : Set ℝ)
      (fun x => ![f x, g x]) := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem df_add (hf : DF f) (hg : DF g) :
    DF (fun x => f x + g x) := by
  have h : DF (fun x : Fin 2 → ℝ => x 0 + x 1) :=
    Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
        (AnalyticSymbol.add (exp := true)))
  exact Set.DefinableFun.comp (df_pair hf hg) h

private theorem df_mul (hf : DF f) (hg : DF g) :
    DF (fun x => f x * g x) := by
  have h : DF (fun x : Fin 2 → ℝ => x 0 * x 1) :=
    Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
        (AnalyticSymbol.mul (exp := true)))
  exact Set.DefinableFun.comp (df_pair hf hg) h

private theorem df_neg (hf : DF f) : DF (fun x => -f x) := by
  have h : DF (fun x : Fin 1 → ℝ => -(x 0)) :=
    Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
        (AnalyticSymbol.neg (exp := true)))
  exact Set.DefinableFun.comp (g := fun x _ => f x) (fun _ => hf) h

private theorem df_sub (hf : DF f) (hg : DF g) :
    DF (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact df_add hf (df_neg hg)

private theorem df_exp (hf : DF f) : DF (fun x => Real.exp (f x)) := by
  have h : DF (fun x : Fin 1 → ℝ => Real.exp (x 0)) :=
    Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
        AnalyticSymbol.exponential)
  exact Set.DefinableFun.comp (g := fun x _ => f x) (fun _ => hf) h

private theorem ds_eq (hf : DF f) (hg : DF g) :
    DS {x | f x = g x} :=
  Set.DefinableFun.ofPred_eq hf hg

private theorem ds_lt (hf : DF f) (hg : DF g) :
    DS {x | f x < g x} := by
  have h : (∅ : Set ℝ).Definable (analyticLanguage true)
      {x : Fin 2 → ℝ | x 0 < x 1} := by
    apply Set.empty_definable_iff.mpr
    let R : (analyticLanguage true).Relations 2 := OrderSymbol.lt
    let t : Fin 2 → (analyticLanguage true).Term (Fin 2) :=
      fun i => .var i
    refine ⟨Language.Relations.formula (L := analyticLanguage true) R t, ?_⟩
    ext x
    exact (Language.Formula.realize_rel (L := analyticLanguage true)
      (v := x) (R := R) (ts := t)).symm
  exact Set.Definable.preimage_map (df_pair hf hg) (h.mono (subset_univ _))

private theorem ds_le (hf : DF f) (hg : DF g) :
    DS {x | f x ≤ g x} := by
  have h := Set.Definable.compl (ds_lt hg hf)
  change DS {x | ¬g x < f x} at h
  simpa only [not_lt] using h

private theorem df_ite {p : (ι → ℝ) → Prop} [DecidablePred p]
    (hp : DS {x | p x}) (hf : DF f) (hg : DF g) :
    DF (fun x => if p x then f x else g x) :=
  Set.DefinableFun.ite hp hf hg

private theorem df_max (hf : DF f) (hg : DF g) :
    DF (fun x => max (f x) (g x)) := by
  simp only [max_def]
  exact df_ite (p := fun x => f x ≤ g x) (ds_le hf hg) hg hf

private theorem inv_spec (x y : ℝ) :
    x⁻¹ = y ↔ (x = 0 ∧ y = 0) ∨ x * y = 1 := by
  constructor
  · rintro rfl
    by_cases hx : x = 0
    · exact Or.inl ⟨hx, by rw [hx, inv_zero]⟩
    · exact Or.inr (mul_inv_cancel₀ hx)
  · rintro (⟨rfl, rfl⟩ | h)
    · exact inv_zero
    · have hx : x ≠ 0 := by
        intro hx
        rw [hx, zero_mul] at h
        exact zero_ne_one h
      calc
        x⁻¹ = x⁻¹ * (x * y) := by rw [h, mul_one]
        _ = y := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]

private theorem df_inv [Finite ι] (hf : DF f) :
    DF (fun x => (f x)⁻¹) := by
  have hu := df_pre (some : ι → Option ι) hf
  have hv := df_proj (none : Option ι)
  change DS {z : Option ι → ℝ | (f (z ∘ some))⁻¹ = z none}
  simp only [inv_spec]
  exact ds_or
    (ds_and (ds_eq hu (df_const 0)) (ds_eq hv (df_const 0)))
    (ds_eq (df_mul hu hv) (df_const 1))

private theorem df_div [Finite ι] (hf : DF f) (hg : DF g) :
    DF (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact df_mul hf (df_inv hg)

private theorem df_sqrt [Finite ι] (hf : DF f) :
    DF (fun x => Real.sqrt (f x)) := by
  have hu := df_pre (some : ι → Option ι) hf
  have hv := df_proj (none : Option ι)
  change DS {z : Option ι → ℝ | Real.sqrt (f (z ∘ some)) = z none}
  simp only [Real.sqrt_eq_cases]
  exact ds_or
    (ds_and (ds_eq (df_mul hv hv) hu) (ds_le (df_const 0) hv))
    (ds_and (ds_lt hu (df_const 0)) (ds_eq hv (df_const 0)))

private theorem df_sum (s : Finset κ) (u : κ → (ι → ℝ) → ℝ)
    (hu : ∀ i, DF (u i)) : DF (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact df_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact df_add (hu i) ih

private theorem df_rho {n : ℕ} {ρ : Space n → ℝ}
    (hρ : DefinableGraph true univ
      (fun x : (univ : Set (Space n)) => fun _ : Fin 1 => ρ x.val)) :
    DF ρ := by
  unfold DefinableGraph at hρ
  let u : Fin n ⊕ Fin 1 → Option (Fin n) :=
    Sum.elim some (fun _ => none)
  change DS (Function.tupleGraph ρ)
  refine ds_congr (Set.Definable.preimage_comp u hρ) ?_
  intro z
  change (∃ x : (univ : Set (Space n)), x.val ∈ (univ : Set (Space n)) ∧
    (∀ i, z (some i) = x.val i) ∧ ∀ _ : Fin 1, z none = ρ x.val) ↔
      ρ (z ∘ some) = z none
  constructor
  · rintro ⟨x, _, hx, hy⟩
    have he : z ∘ some = x.val := funext hx
    exact (congrArg ρ he).trans (hy 0).symm
  · intro h
    exact ⟨⟨z ∘ some, mem_univ _⟩, mem_univ _, fun _ => rfl,
      fun _ => h.symm⟩

private theorem df_affine {n : ℕ} (P : Space n →ᵃ[ℝ] Space n) (i : Fin n) :
    DF (fun x => P x i) := by
  let e : Fin n → Space n := fun j k => if j = k then 1 else 0
  have hsum (x : Space n) : (∑ j, x j • e j) = x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [e]
    · intro j _ hj
      simp [e, hj]
    · simp
  have he : (fun x : Space n => P x i) =
      fun x : Space n => (∑ j, x j * P.linear (e j) i) + P 0 i := by
    funext x
    have hp : P (x + 0) = P.linear x + P 0 := P.map_vadd 0 x
    rw [add_zero] at hp
    have hl : P.linear x = ∑ j, x j • P.linear (e j) := by
      calc
        P.linear x = P.linear (∑ j, x j • e j) :=
          congrArg P.linear (hsum x).symm
        _ = ∑ j, x j • P.linear (e j) := by
          simp only [map_sum, map_smul]
    simp only [hp, hl, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact df_add
    (df_sum Finset.univ (fun j (x : Space n) => x j * P.linear (e j) i)
      (fun j => df_mul (df_proj j) (df_const (P.linear (e j) i))))
    (df_const (P 0 i))

private theorem ds_hull {n : ℕ} (s : Finset (Space n)) :
    DS (convexHull ℝ (↑s : Set (Space n))) := by
  classical
  let S : Set (Fin n ⊕ ↥s → ℝ) :=
    {z | (∀ v : s, 0 ≤ z (.inr v)) ∧
      (∑ v : s, z (.inr v)) = 1 ∧
      ∀ i : Fin n, (∑ v : s, z (.inr v) * v.val i) = z (.inl i)}
  have ht (v : s) : DF (fun z : Fin n ⊕ ↥s → ℝ => z (.inr v)) :=
    df_proj (Sum.inr v)
  have hS : DS S := by
    unfold S
    refine ds_and ?_ (ds_and ?_ ?_)
    · apply ds_all
      intro v
      exact ds_le (df_const 0) (ht v)
    · exact ds_eq
        (df_sum Finset.univ
          (fun (v : s) (z : Fin n ⊕ ↥s → ℝ) => z (.inr v)) ht)
        (df_const 1)
    · apply ds_all
      intro i
      exact ds_eq
        (df_sum Finset.univ
          (fun (v : s) (z : Fin n ⊕ ↥s → ℝ) => z (.inr v) * v.val i)
          (fun v => df_mul (ht v) (df_const (v.val i))))
        (df_proj (Sum.inl i))
  refine ds_congr (Set.Definable.exists_of_finite hS) ?_
  intro x
  change (∃ w : s → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
    ∀ i : Fin n, (∑ v : s, w v * v.val i) = x i) ↔
      x ∈ convexHull ℝ (↑s : Set (Space n))
  constructor
  · rintro ⟨w, hn, hw, hx⟩
    refine mem_convexHull_of_exists_fintype w (fun v => v.val)
      hn hw (fun v => v.property) ?_
    funext i
    rw [Finset.sum_apply]
    exact hx i
  · intro hx
    obtain ⟨w, hn, hw, he⟩ := Finset.mem_convexHull'.mp hx
    refine ⟨fun v => w v.val, fun v => hn _ v.property,
      (s.sum_attach w).trans hw, ?_⟩
    intro i
    have h : (∑ v : s, w v.val • v.val) = x :=
      (s.sum_attach (fun v => w v • v)).trans he
    have hi := congrFun h i
    rw [Finset.sum_apply] at hi
    exact hi

private theorem ds_space {n : ℕ} (K : OMA.S_arxiv_2611_16672_c2.Complex n)
    (hK : K.faces.Finite) : DS K.space := by
  classical
  unfold Geometry.SimplicialComplex.space
  rw [← hK.coe_toFinset]
  exact Set.definable_biUnion_finset
    (f := fun s : Finset (Space n) => convexHull ℝ (↑s : Set (Space n)))
    (fun s => ds_hull s) hK.toFinset

private theorem graph_of_coords {n : ℕ} (A : Set (Space n))
    (u : Space n → Space n) (hA : DS A)
    (hu : ∀ i, DF (fun x => u x i)) :
    DefinableGraph true univ (fun x : A => u x.val) := by
  let π : Fin n → Fin n ⊕ Fin n := Sum.inl
  have hs : DS {z : Fin n ⊕ Fin n → ℝ | z ∘ π ∈ A} :=
    Set.Definable.preimage_comp π hA
  have ht : DS {z : Fin n ⊕ Fin n → ℝ |
      ∀ i, z (.inr i) = u (z ∘ π) i} := by
    apply ds_all
    intro i
    exact ds_eq (df_proj (Sum.inr i)) (df_pre π (hu i))
  unfold DefinableGraph
  refine ds_congr (ds_and hs ht) ?_
  intro z
  constructor
  · rintro ⟨hz, he⟩
    exact ⟨⟨z ∘ π, hz⟩, mem_univ _, fun _ => rfl, he⟩
  · rintro ⟨x, _, hx, hy⟩
    have he : z ∘ π = x.val := funext hx
    change z ∘ π ∈ A ∧ ∀ i, z (.inr i) = u (z ∘ π) i
    rw [he]
    exact ⟨x.property, hy⟩

private theorem solution_aux :
    OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro n K hK P ρ hρ φ d F
  let r : Space n → ℝ := fun x => ρ (P x)
  let v : Space n → Space n := fun x => (r x)⁻¹ • (x - P x)
  let u : Space n → ℝ := fun x => d (v x)
  have hP : Set.DefinableMap (analyticLanguage true) (univ : Set ℝ)
      (fun x => P x) :=
    fun i => df_affine P i
  have hr : DF r :=
    Set.DefinableFun.comp hP (df_rho hρ)
  have hv (i : Fin n) : DF (fun x => v x i) :=
    df_mul (df_inv hr) (df_sub (df_proj i) (hP i))
  have hu : DF u := by
    unfold u d
    apply df_sqrt
    simp only [pow_two]
    exact df_sum Finset.univ (fun i x => v x i * v x i)
      (fun i => df_mul (hv i) (hv i))
  have hφ : DF (fun x => φ (u x)) := by
    have he := df_exp (df_div (df_const (-1)) (df_sub (df_const 1) hu))
    exact df_ite (p := fun x => 0 < u x ∧ u x < 1)
      (ds_and (ds_lt (df_const 0) hu) (ds_lt hu (df_const 1)))
      (df_mul hu (df_exp (df_neg (df_div he hu))))
      (df_max hu (df_const 0))
  have hF (i : Fin n) : DF (fun x => F (v x) i) :=
    df_mul (df_sub (df_div hφ hu) (df_const 1)) (hv i)
  refine graph_of_coords K.space (fun x => x + r x • F (v x))
    (ds_space K hK) ?_
  intro i
  exact df_add (df_proj i) (df_mul hr (hF i))

end OMA

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := OMA.solution_aux
