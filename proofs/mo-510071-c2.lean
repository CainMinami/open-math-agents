import OMAStatements.S_mo_510071_c2

open OMA.S_mo_510071_c2
open Filter Topology

noncomputable section
namespace BorelCounterexample

variable {G : Type} [Group G] [TopologicalSpace G]

private lemma positive (t : Weights) : ∃ i, 0 < t.w i := by
  obtain ⟨s, _, hs⟩ := t.total
  by_contra! h
  have hz : ∑ i ∈ s, t.w i = 0 := Finset.sum_eq_zero fun i _ =>
    le_antisymm (h i) (t.nonneg i)
  exact zero_ne_one (hz.symm.trans hs)

private def coord (i : ℕ) (e : EG G) : G :=
  if h : 0 < e.t.w i then e.label i h else 1

private lemma coord_cont (i : ℕ) (e : EG G) (h : 0 < e.t.w i) :
    ContinuousAt (coord i) e := by
  rw [continuousAt_def]
  intro A hA
  obtain ⟨U, hUA, hU, he⟩ := mem_nhds_iff.mp hA
  have ho : IsOpen {a : EG G | ∃ ha, a.label i ha ∈ U} :=
    TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨i, U, hU, rfl⟩)
  refine mem_of_superset (ho.mem_nhds (show e ∈ _ from ⟨h, ?_⟩)) ?_
  · simpa only [coord, dif_pos h] using he
  · rintro a ⟨ha, h'⟩
    change coord i a ∈ A
    rw [coord, dif_pos ha]
    exact hUA h'

private def pick (e : EG G) : G :=
  e.label (positive e.t).choose (positive e.t).choose_spec

omit [TopologicalSpace G] in
private lemma pick_smul (g : G) (e : EG G) : pick (g • e) = g * pick e := rfl

/-- 同一底单形的任意两个提升之差在正权重坐标中连续，因而是常值。 -/
private lemma compareLifts [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    {n : ℕ} (s t : Sing (EG G) n) (h : ∀ z, base (s z) = base (t z)) :
    ∃ g : G, ∀ z, s z = g • t z := by
  have hh : ∀ z, ∃ g : G, g • t z = s z := fun z => Quotient.exact (h z)
  choose k hk using hh
  have hc : Continuous k := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨i, hi⟩ := positive (t z).t
    have hi' : 0 < (s z).t.w i := by rw [← hk]; exact hi
    have ho : IsOpen {a : EG G | 0 < a.t.w i} :=
      TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨i, Set.Ioi 0, isOpen_Ioi, rfl⟩)
    have hs := (coord_cont i (s z) hi').comp s.continuous.continuousAt
    have ht := (coord_cont i (t z) hi).comp t.continuous.continuousAt
    apply (hs.mul ht.inv).congr_of_eventuallyEq
    filter_upwards [(ho.preimage t.continuous).mem_nhds hi] with y hy
    change 0 < (t y).t.w i at hy
    change k y = coord i (s y) * (coord i (t y))⁻¹
    rw [← hk, coord, dif_pos (show 0 < (k y • t y).t.w i from hy), coord, dif_pos hy]
    exact (mul_inv_cancel_right (k y) ((t y).label i hy)).symm
  refine ⟨k (stdSimplex.vertex 0), fun z => ?_⟩
  rw [TotallyDisconnectedSpace.eq_of_continuous k hc _ z]
  exact (hk z).symm

private def lineWeights (z : Simplex 1) : Weights where
  w i := if i = 0 then z 0 else if i = 1 then z 1 else 0
  nonneg i := by split_ifs <;> simp
  total := by
    refine ⟨{0, 1}, ?_, ?_⟩
    · intro i hi
      simp at hi
      simp [hi.1, hi.2]
    · simpa using stdSimplex.add_eq_one z

private lemma line_cont (i : ℕ) : Continuous (fun z => (lineWeights z).w i) := by
  unfold lineWeights
  dsimp
  split_ifs
  · exact (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
  · exact (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
  · exact continuous_const

/-- 从第 0 个因子的 g 走到第 1 个因子的单位元。 -/
private def line (g : G) : Sing (EG G) 1 where
  toFun z := ⟨lineWeights z, fun i _ => if i = 0 then g else 1⟩
  continuous_toFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ (⟨i, U, hU, rfl⟩ | ⟨i, U, hU, rfl⟩)
    · exact hU.preimage (line_cont i)
    · change IsOpen {z : Simplex 1 | ∃ _ : 0 < (lineWeights z).w i,
        (if i = 0 then g else 1) ∈ U}
      by_cases h : (if i = 0 then g else 1) ∈ U
      · simpa [h] using isOpen_lt (continuous_const (y := (0 : ℝ))) (line_cont i)
      · simp [h]

private lemma line_start (g : G) :
    line g (stdSimplex.vertex 0) = g • line (1 : G) (stdSimplex.vertex 0) := by
  let w := lineWeights (stdSimplex.vertex 0)
  change EG.mk w (fun i _ => if i = 0 then g else 1) =
    EG.mk w (fun i _ => g * (if i = 0 then (1 : G) else 1))
  congr 1
  funext i hi
  by_cases h : i = 0
  · simp [h]
  · simp [w, lineWeights, h, stdSimplex.vertex] at hi

private lemma line_end (g : G) :
    line g (stdSimplex.vertex 1) = line (1 : G) (stdSimplex.vertex 1) := by
  let w := lineWeights (stdSimplex.vertex 1)
  change EG.mk w (fun i _ => if i = 0 then g else 1) =
    EG.mk w (fun i _ => if i = 0 then (1 : G) else 1)
  congr 1
  funext i hi
  by_cases h : i = 0
  · simp [w, lineWeights, h, stdSimplex.vertex] at hi
  · simp [h]

private abbrev P := Multiplicative ℤ_[2]

private lemma character : ∃ χ : P → ℚ, (∀ g k, χ (g * k) = χ g + χ k) ∧
    χ (Multiplicative.ofAdd 1) = 1 := by
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).injective.out
    (Int.castAddHom ℤ_[2]).toIntLinearMap Int.cast_injective (Int.castAddHom ℚ).toIntLinearMap
  refine ⟨fun g => f g.toAdd, fun g k => map_add f g.toAdd k.toAdd, ?_⟩
  change f (1 : ℤ_[2]) = 1
  simpa using hf 1

omit [Group G] in
private lemma face_vertex {n : ℕ} (s : Sing (EG G) (n+1)) (i : Fin (n+2))
    (j : Fin (n+1)) :
    face s i (stdSimplex.vertex j) = s (stdSimplex.vertex (i.succAbove j)) := by
  change s (stdSimplex.map i.succAbove (stdSimplex.vertex j)) = _
  rw [stdSimplex.map_vertex]

private def cocycle (χ : P → ℚ) : Representatives P Unit 1 0 :=
  fun s _ => χ (pick (s (stdSimplex.vertex 1))) - χ (pick (s (stdSimplex.vertex 0)))

private lemma descends (χ : P → ℚ) (hχ : ∀ g k, χ (g * k) = χ g + χ k) :
    localCochain (cocycle χ) := by
  constructor
  · intro s u
    simp [d, Fin.sum_univ_two, cocycle]
  · intro s t h f _
    obtain ⟨g, hg⟩ := compareLifts s t (DFunLike.congr_fun h)
    rw [boundary]
    intro u
    dsimp only [cocycle]
    rw [hg, hg, pick_smul, pick_smul, hχ, hχ]
    ring

private lemma closed (χ : P → ℚ) (s : Sing (EG P) 2) :
    boundary 0 (horizontal (cocycle χ) s) := by
  rw [boundary]
  intro u
  simp only [horizontal, d, Nat.reduceAdd, Fin.sum_univ_three, cocycle, face_vertex]
  change (-1 : ℚ)^0 * (χ (pick (s (stdSimplex.vertex 2))) - χ (pick (s (stdSimplex.vertex 1)))) +
    (-1 : ℚ)^1 * (χ (pick (s (stdSimplex.vertex 2))) - χ (pick (s (stdSimplex.vertex 0)))) +
    (-1 : ℚ)^2 * (χ (pick (s (stdSimplex.vertex 1))) - χ (pick (s (stdSimplex.vertex 0)))) = 0
  ring

omit [Group G] in
private lemma face_point (s : Sing (EG G) 1) (i : Fin 2) (z : Simplex 0) :
    face s i z = s (stdSimplex.vertex (i.succAbove 0)) := by
  rw [Subsingleton.elim z (stdSimplex.vertex 0), face_vertex]

private lemma equal_values (b : Representatives P Unit 0 0) (hb : localCochain b)
    (s t : Sing (EG P) 0) (g : P) (hg : ∀ z, s z = g • t z) (u : Sing Unit 0) :
    b s u = b t u := by
  have h : project s = project t := by
    apply ContinuousMap.ext
    intro z
    change base (s z) = base (t z)
    rw [hg]
    exact Quotient.sound ⟨g, rfl⟩
  have hf : ∀ x : Unit, (frame (t (stdSimplex.vertex 0)) (ContinuousMap.id Unit x)).val =
      (frame (s (stdSimplex.vertex 0)) x).val := by
    intro x
    rw [hg]
    symm
    exact Quotient.sound ⟨g, Prod.ext rfl (Subsingleton.elim _ _)⟩
  have he := hb.2 s t h (ContinuousMap.id Unit) hf
  rw [boundary] at he
  exact (sub_eq_zero.mp (he u)).symm

private lemma same_difference (b : Representatives P Unit 0 0) (hb : localCochain b)
    (g : P) (u : Sing Unit 0) :
    horizontal b (line g) u = horizontal b (line (1 : P)) u := by
  have he : face (line g) 0 = face (line (1 : P)) 0 := by
    ext z : 1
    rw [face_point, face_point]
    exact line_end g
  have hs : b (face (line g) 1) u = b (face (line (1 : P)) 1) u := by
    apply equal_values b hb _ _ g
    intro z
    rw [face_point, face_point]
    exact line_start g
  simp only [horizontal, d, Nat.reduceAdd, Fin.sum_univ_two, he, hs]

end BorelCounterexample

open BorelCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510071_c2.main) := by
  intro hall
  obtain ⟨χ, hχ, h1⟩ := character
  obtain ⟨b, hb, he⟩ := hall P Unit 0 0 (cocycle χ) (descends χ hχ) (closed χ)
  let u : Sing Unit 0 := ContinuousMap.const _ ()
  let g : P := Multiplicative.ofAdd 1
  have eq (k : P) : horizontal b (line k) u = cocycle χ (line k) u := by
    have hh := he (line k)
    rw [boundary] at hh
    exact sub_eq_zero.mp (hh u)
  have h := same_difference b hb g u
  rw [eq, eq] at h
  dsimp only [cocycle] at h
  rw [line_end g, line_start g, pick_smul, hχ, show χ g = 1 from h1] at h
  linarith

end
