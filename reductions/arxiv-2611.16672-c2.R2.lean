import OMAStatements.S_arxiv_2611_16672_c2

-- Reduction arxiv-2611.16672-c2.R2 of strict smooth triangulation
-- Credit: @winsid96
-- Source: https://arxiv.org/abs/2611.16672, sections 1.2 and 3.2

/-!
A strong triangulation has separate smooth extensions on the closed
simplices. We reduce the passage to one extension to a question just
about finite complexes. Ask for a face-preserving change of parameters
whose barycentric coordinate functions are smooth on ambient space.

Instead of matching jets, transfer discarded weights to one fixed vertex.
All the projections then commute, with composition given by intersection.
The proof below implements this identity using sums over a finite set V.
It applies in arbitrary dimension. The strong triangulation conjecture
and the construction of the change of parameters remain as hypotheses.
-/

namespace OMA.R_arxiv_2611_16672_c2_R2

open Set Filter
open scoped Topology ContDiff Classical

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Set E} {V : Finset E} {w : E → E → ℝ} {a : E}

/-- In a barycentric sum, send the vertices outside the selected subset
to a single vertex a. Smoothness only uses the scalar weights. -/
lemma collapse_smooth (hw : ∀ i ∈ V, ContDiff ℝ ∞ (w i)) (a : E) (r : Finset E) :
    ContDiff ℝ ∞ (fun x => ∑ i ∈ V, w i x • (if i ∈ r then i else a)) :=
  ContDiff.sum fun i hi => (hw i hi).smul_const _

lemma collapse_mem {x : E} (hn : ∀ i ∈ V, 0 ≤ w i x) (ht : ∑ i ∈ V, w i x = 1)
    {r s : Finset E} (u : r ⊆ s) (h : a ∈ s) :
    (∑ i ∈ V, w i x • (if i ∈ r then i else a)) ∈ convexHull ℝ (s : Set E) := by
  apply (convex_convexHull ℝ _).sum_mem hn ht
  intro i _
  apply subset_convexHull
  split
  · exact u (by assumption)
  · exact h

lemma collapse_eq {x : E} {r t : Finset E} (a : E)
    (h : ∀ i ∈ V, w i x ≠ 0 → (i ∈ r ↔ i ∈ t)) :
    (∑ i ∈ V, w i x • (if i ∈ r then i else a)) =
      ∑ i ∈ V, w i x • (if i ∈ t then i else a) := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases z : w i x = 0
  · simp [z]
  simp only [h i hi z]

lemma collapse_full {x : E} {r : Finset E} (a : E)
    (h : ∀ i ∈ V, w i x ≠ 0 → i ∈ r) :
    (∑ i ∈ V, w i x • (if i ∈ r then i else a)) = ∑ i ∈ V, w i x • i := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases z : w i x = 0
  · simp [z]
  rw [if_pos (h i hi z)]


/-- Work around one vertex a. The argument r records the coordinates that
are left in place, with all other weight transferred to a. When adding a
new simplex s, correct the current extension by its error on r ∩ s.
On every old simplex that error is zero, including on its subfaces. -/
lemma glue_at_vertex (hw : ∀ i ∈ V, ContDiff ℝ ∞ (w i))
    (hn : ∀ x ∈ X, ∀ i ∈ V, 0 ≤ w i x) (ht : ∀ x ∈ X, ∑ i ∈ V, w i x = 1)
    (f : E → E) (S : Finset (Finset E))
    (data : ∀ s ∈ S, a ∈ s ∧ ∃ F : E → E, ContDiff ℝ ∞ F ∧
      EqOn F f (convexHull ℝ (s : Set E))) :
    ∃ G : Finset E → E → E, (∀ r, ContDiff ℝ ∞ (G r)) ∧
      (∀ r t x, (∀ i ∈ V, w i x ≠ 0 → (i ∈ r ↔ i ∈ t)) → G r x = G t x) ∧
      ∀ s ∈ S, ∀ r ⊆ s, ∀ x ∈ X,
        G r x = f (∑ i ∈ V, w i x • (if i ∈ r then i else a)) := by
  let P (r : Finset E) (x : E) := ∑ i ∈ V, w i x • (if i ∈ r then i else a)
  have smooth (r) : ContDiff ℝ ∞ (P r) := collapse_smooth hw a r
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,fun _ => contDiff_const,fun _ _ _ _ => rfl,by simp⟩
  | @insert s S _ ih =>
    obtain ⟨ha,F,d,e⟩ := data s (Finset.mem_insert_self _ _)
    obtain ⟨G,u,b,c⟩ := ih (fun t h => data t (Finset.mem_insert_of_mem h))
    let H (r : Finset E) (x : E) := G r x + (F (P (r ∩ s) x) - G (r ∩ s) x)
    refine ⟨H,fun r => (u r).add ((d.comp (smooth (r ∩ s))).sub (u _)),?_,?_⟩
    · intro r t x k
      have j : ∀ i ∈ V, w i x ≠ 0 → (i ∈ r ∩ s ↔ i ∈ t ∩ s) := by
        intro i hi hne
        rw [Finset.mem_inter,Finset.mem_inter,k i hi hne]
      have eq : P (r ∩ s) x = P (t ∩ s) x := collapse_eq a j
      unfold H
      rw [eq,b _ _ _ j,b _ _ _ k]
    · intro t u r hr x hx
      have matchF (z : Finset E) (hz : z ⊆ s) : F (P z x) = f (P z x) :=
        e (collapse_mem (hn x hx) (ht x hx) hz ha)
      change H r x = f (P r x)
      unfold H
      rcases Finset.mem_insert.mp u with rfl|h
      · rw [Finset.inter_eq_left.mpr hr,matchF _ hr]
        rw [add_comm,sub_add_cancel]
      · have agree : G (r ∩ s) x = f (P (r ∩ s) x) :=
          c t h _ (Finset.inter_subset_left.trans hr) x hx
        rw [agree,matchF _ Finset.inter_subset_right,sub_self,add_zero]
        exact c t h r hr x hx


/-- Average the extensions from the vertex stars using the original
smooth weights. A term with positive weight lies on its own star. -/
theorem smooth_pullback (hw : ∀ i ∈ V, ContDiff ℝ ∞ (w i))
    (hn : ∀ x ∈ X, ∀ i ∈ V, 0 ≤ w i x) (ht : ∀ x ∈ X, ∑ i ∈ V, w i x = 1)
    (f : E → E) (S : Finset (Finset E))
    (data : ∀ s ∈ S, ∃ F : E → E, ContDiff ℝ ∞ F ∧
      EqOn F f (convexHull ℝ (s : Set E)))
    (supp : ∀ x ∈ X, ∃ s ∈ S, ∀ i ∈ V, w i x ≠ 0 → i ∈ s) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧
      ∀ x ∈ X, F x = f (∑ i ∈ V, w i x • i) := by
  have star (a : E) : ∃ H : E → E, ContDiff ℝ ∞ H ∧
      ∀ x ∈ X, a ∈ V → w a x ≠ 0 → H x = f (∑ i ∈ V, w i x • i) := by
    let T := S.filter fun s => a ∈ s
    have ok (s) (h : s ∈ T) := Finset.mem_filter.mp h
    obtain ⟨G,u,b,c⟩ := glue_at_vertex (a := a) hw hn ht f T
      (fun s h => ⟨(ok s h).2,data s (ok s h).1⟩)
    refine ⟨G V,u V,?_⟩
    intro x hx ha nz
    obtain ⟨s,h,mem⟩ := supp x hx
    have k : s ∈ T := Finset.mem_filter.mpr ⟨h,mem a ha nz⟩
    have eq : G V x = G s x := b V s x (fun i hi n => iff_of_true hi (mem i hi n))
    rw [eq,c s k s (Finset.Subset.refl _) x hx,collapse_full a mem]
  choose H u b using star
  refine ⟨fun x => ∑ a ∈ V, w a x • H a x,
    ContDiff.sum (fun i hi => (hw i hi).smul (u i)),?_⟩
  intro x hx
  calc
    _ = ∑ a ∈ V, w a x • f (∑ i ∈ V, w i x • i) := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases z : w a x = 0
      · rw [z,zero_smul,zero_smul]
      rw [b a x hx ha z]
    _ = _ := by rw [← Finset.sum_smul,ht x hx,one_smul]

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Set E} {V : Finset E} {w : E → E → ℝ} {a : E}

/-- Restricting a smooth function to a face determines every directional
derivative parallel to that face at a point of its relative interior. -/
lemma along_face {f g : E → E} {s : Set E} {x v : E} (hx : x ∈ intrinsicInterior ℝ s)
    (hv : v ∈ (affineSpan ℝ s).direction) (e : EqOn f g s)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    fderiv ℝ f x v = fderiv ℝ g x v := by
  obtain ⟨p,hp,rfl⟩ := mem_intrinsicInterior.mp hx
  let L : ℝ → affineSpan ℝ s := fun t =>
    ⟨(p : E) + t • v, by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ s).direction.smul_mem t hv) p.property⟩
  have cont : Continuous L := by
    exact (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have base : L 0 = p := Subtype.ext (by simp [L])
  have mem : ∀ᶠ t : ℝ in 𝓝 0, (p : E) + t • v ∈ s := by
    exact (show Tendsto L (𝓝 0) (𝓝 p) by simpa only [base] using cont.tendsto 0)
      (mem_interior_iff_mem_nhds.mp hp)
  have h : (fun t : ℝ => f ((p : E) + t • v)) =ᶠ[𝓝 0]
      (fun t => g ((p : E) + t • v)) := mem.mono (fun _ u => e u)
  rw [← df.lineDeriv_eq_fderiv,← dg.lineDeriv_eq_fderiv]
  exact h.deriv_eq

lemma on_simplex {f g : E → E} {s : Set E} {x v : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ s))
    (hv : v ∈ (affineSpan ℝ s).direction) (e : EqOn f g (convexHull ℝ s))
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    fderiv ℝ f x v = fderiv ℝ g x v :=
  along_face hx (by rwa [affineSpan_convexHull]) e df dg

end

section

open OMA.S_arxiv_2611_16672_c2

/-- Intersect the two graph conditions on a common product and quantify
over the intermediate tuple of real coordinates. -/
lemma graph_comp {n : ℕ} {X Y Z : Set (Space n)}
    (p : X ≃ₜ Y) (h : Y ≃ₜ Z)
    (dp : DefinableGraph true univ (fun x => (p x).val))
    (dh : DefinableGraph true univ (fun x => (h x).val)) :
    DefinableGraph true univ (fun x => ((p.trans h) x).val) := by
  let a : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim (fun i => .inl (.inl i)) Sum.inr
  let b : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin n :=
    Sum.elim Sum.inr (fun j => .inl (.inr j))
  unfold DefinableGraph at *
  have d := ((dp.preimage_comp a).inter (dh.preimage_comp b)).exists_of_finite
  convert d using 1
  ext z
  change (∃ x : X, x.val ∈ univ ∧ (∀ i, z (.inl i) = x.val i) ∧
      ∀ j, z (.inr j) = (h (p x)).val j) ↔
    ∃ y : Space n, (∃ x : X, x.val ∈ univ ∧
        (∀ i, z (.inl i) = x.val i) ∧ ∀ j, y j = (p x).val j) ∧
      ∃ u : Y, u.val ∈ univ ∧ (∀ i, y i = u.val i) ∧ ∀ j, z (.inr j) = (h u).val j
  constructor
  · rintro ⟨x,hx,s,t⟩
    exact ⟨_,⟨x,hx,s,fun _ => rfl⟩,p x,mem_univ _,fun _ => rfl,t⟩
  · rintro ⟨y,⟨x,hx,s,r⟩,u,_,t,f⟩
    have eq : u = p x := Subtype.ext ((funext t).symm.trans (funext r))
    exact ⟨x,hx,s,by rwa [eq] at f⟩

end

open OMA.S_arxiv_2611_16672_c2

/-- Strong triangulation. The extension for each closed simplex can be
chosen separately. No regularity across simplices is assumed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Set (Space n)), IsCompact A → DefinableSet false A →
    ∃ K : OMA.S_arxiv_2611_16672_c2.Complex n, K.faces.Finite ∧ ∃ h : K.space ≃ₜ A,
      DefinableGraph true univ (fun x => (h x).val) ∧
      ∃ f : Space n → Space n, (∀ x : K.space, f x.val = (h x).val) ∧
      ∀ s ∈ K.faces, ∃ F : Space n → Space n, ContDiff ℝ ∞ F ∧ EqOn F f (hull s) ∧
        ∀ x ∈ intrinsicInterior ℝ (hull s),
          ∀ v ∈ (affineSpan ℝ (s : Set (Space n))).direction, fderiv ℝ F x v = 0 → v = 0

/-- Smooth barycentric coordinates after a change of parameters on the
source alone. Only the resulting map on the complex must be definable.
It must preserve the relative interiors and be immersive there. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n), K.faces.Finite →
    ∃ p : K.space ≃ₜ K.space, DefinableGraph true univ (fun x => (p x).val) ∧
    ∃ (V : Finset (Space n)) (w : Space n → Space n → ℝ),
      (∀ i ∈ V, ContDiff ℝ ∞ (w i)) ∧
      (∀ x ∈ K.space, ∀ i ∈ V, 0 ≤ w i x) ∧ (∀ x ∈ K.space, ∑ i ∈ V, w i x = 1) ∧
      (∀ s ∈ K.faces, ∀ x ∈ hull s, ∀ i ∈ V, w i x ≠ 0 → i ∈ s) ∧
      let P (x : Space n) := ∑ i ∈ V, w i x • i
      (∀ x : K.space, P x.val = (p x).val) ∧
      ∀ s ∈ K.faces, MapsTo P (hull s) (hull s) ∧
        ∀ x ∈ intrinsicInterior ℝ (hull s), P x ∈ intrinsicInterior ℝ (hull s) ∧
          ∀ v ∈ (affineSpan ℝ (s : Set (Space n))).direction,
            fderiv ℝ P x v ∈ (affineSpan ℝ (s : Set (Space n))).direction ∧
            (fderiv ℝ P x v = 0 → v = 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_16672_c2.main := by
  intro hs hb n A c d
  obtain ⟨K,fin,h,dh,f,ef,localData⟩ := hs n A c d
  obtain ⟨p,dp,V,w,hw,hn,ht,supp,ep,act⟩ := hb n K fin
  let P (x : Space n) := ∑ i ∈ V, w i x • i
  have smooth : ContDiff ℝ ∞ P := ContDiff.sum fun i hi => (hw i hi).smul_const i
  have onFace (s) (u : s ∈ fin.toFinset) :
      ∃ F : Space n → Space n, ContDiff ℝ ∞ F ∧ EqOn F f (convexHull ℝ (s : Set (Space n))) := by
    obtain ⟨F,b,e,_⟩ := localData s (fin.mem_toFinset.mp u)
    exact ⟨F,b,e⟩
  have cover (x) (u : x ∈ K.space) : ∃ s ∈ fin.toFinset, ∀ i ∈ V, w i x ≠ 0 → i ∈ s := by
    obtain ⟨s,a,b⟩ := Geometry.SimplicialComplex.mem_space_iff.mp u
    exact ⟨s,fin.mem_toFinset.mpr a,supp s a x b⟩
  obtain ⟨F,b,e⟩ := smooth_pullback hw hn ht f _ onFace cover
  have agree : EqOn F (f ∘ P) K.space := fun _ u => e _ u
  refine ⟨K,fin,p.trans h,graph_comp p h dp dh,univ,isOpen_univ,subset_univ _,
    F,b.contDiffOn,?_,?_⟩
  · intro x
    change F x.val = (h (p x)).val
    rw [agree x.property,Function.comp_apply,show P x.val = (p x).val from ep x,ef]
  intro s a x hx v hv z
  obtain ⟨T,t,eq,inj⟩ := localData s a
  have loc : EqOn F (T ∘ P) (hull s) := by
    intro y hy
    exact (agree (Geometry.SimplicialComplex.convexHull_subset_space a hy)).trans
      (eq ((act s a).1 hy)).symm
  have dp' := smooth.differentiable (by simp) x
  have dt := t.differentiable (by simp) (P x)
  have same := on_simplex (s := (s : Set (Space n))) hx hv loc
    (b.differentiable (by simp) x) (dt.comp x dp')
  rw [same,fderiv_comp x dt dp',ContinuousLinearMap.comp_apply] at z
  obtain ⟨inside,rank⟩ := (act s a).2 x hx
  obtain ⟨dir,ker⟩ := rank v hv
  exact ker (inj _ inside _ dir z)


end OMA.R_arxiv_2611_16672_c2_R2
