import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
-- Credit: @drdedge. Prism from @William7743, adapted from @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R1.H1.lean

/-! Pull back from rank-r forms. A nearby frame is obtained by a small
perturbation of the identity on the ambient vector space. The segment
of invertible maps gives a prism inside the rank-r space. -/
/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism
noncomputable section
namespace HodgeMove
open OMA.S_wp_hodge_conjecture Set WordPrism
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
def act (j : ℕ) (f : C(E,F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s)

lemma act_one {j : ℕ} (f : C(E,F)) (s : Simplex j E) :
    act j f (Finsupp.single s 1) = Finsupp.single (f.comp s) 1 := Finsupp.mapDomain_single

lemma act_in {j : ℕ} {X : Set E} {Y : Set F} (f : C(E,F)) (hf : MapsTo f X Y)
    (c : Chain j E) (hc : ChainIn X c) : ChainIn Y (act j f c) := by
  refine carry (act j f) c (fun s : Simplex j F => ∀ x, s x ∈ Y) ?_
  intro s hs b hb
  rw [act_one] at hb
  have e : f.comp s = b := by
    by_contra h
    exact hb (Finsupp.single_eq_of_ne (Ne.symm h))
  subst b
  exact fun x => hf (hc s hs x)

lemma act_boundary (f : C(E,F)) (j : ℕ) (b : Chain (j+1) E) :
    act j f (edge j b) = edge j (act (j+1) f b) := by
  refine agree ((act j f).comp (edge j)) ((edge j).comp (act (j+1) f)) b ?_
  intro s _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, act_one, edge_unit, edge_unit, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, act_one]
  rfl

lemma act_cycle {j : ℕ} (f : C(E,F)) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change edge j c = 0 at hc
    change edge j _ = 0
    rw [← act_boundary, hc, map_zero]

def time (r : BarySimplex 1) : unitInterval :=
  ⟨r.val 1,r.property.1 _,_root_.stdSimplex.le_one _ _⟩

def path (H : C(unitInterval × E,F)) (n : ℕ) (s : Simplex n E) : Block n F :=
  H.comp ⟨fun p => (time p.2, s p.1), ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _ |>.prodMk (s.continuous.comp continuous_fst)⟩

lemma first (H : C(unitInterval × E,F)) (n : ℕ) (s : Simplex n E) :
    slice (path H n s) 0 = (H.curry 0).comp s := by
  have e : time (_root_.stdSimplex.vertex 0) = 0 := by ext; simp [time]
  ext x
  change H (time (_root_.stdSimplex.vertex 0),s x) = H (0,s x)
  rw [e]
lemma last (H : C(unitInterval × E,F)) (n : ℕ) (s : Simplex n E) :
    slice (path H n s) 1 = (H.curry 1).comp s := by
  have e : time (_root_.stdSimplex.vertex 1) = 1 := by ext; simp [time]
  ext x
  change H (time (_root_.stdSimplex.vertex 1),s x) = H (1,s x)
  rw [e]

def drag (H : C(unitInterval × E,F)) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) F :=
  Finsupp.linearCombination ℚ (fun s => prism (path H n s))
lemma drag_one (H : C(unitInterval × E,F)) {n : ℕ} (s : Simplex n E) :
    drag H n (Finsupp.single s 1) = prism (path H n s) := by
  rw [drag,Finsupp.linearCombination_single,one_smul]

lemma drag_edge (H : C(unitInterval × E,F)) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    edge j (drag H j c) = act j (H.curry 0) c - act j (H.curry 1) c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (drag H 0)) (act 0 (H.curry 0) - act 0 (H.curry 1)) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,drag_one,act_one,act_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      first,last]
  | succ j =>
    have h : edge (j+1) (drag H (j+1) c) =
        (act (j+1) (H.curry 0) c - act (j+1) (H.curry 1) c) - drag H j (edge j c) := by
      refine agree ((edge (j+1)).comp (drag H (j+1)))
        ((act (j+1) (H.curry 0) - act (j+1) (H.curry 1)) - (drag H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.comp_apply,drag_one,act_one,act_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,first,
        last,boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,drag_one]
      exact congrArg (fun z : Chain (j+1) F => (-1:ℤ)^i.val • z)
        (prism_face (path H (j+1) s) (path H j (simplexFace s i)) i (fun _ _ => rfl))
    change edge j c = 0 at hc
    rw [h,hc,map_zero (drag H j),sub_zero]

theorem transport {j : ℕ} {X : Set E} {Y : Set F} (H : C(unitInterval × E,F))
    (hH : ∀ t, MapsTo (fun x => H (t,x)) X Y) (q : Module.Dual ℚ (Chain j F))
    (hq : ∀ b, ChainIn Y b → q (edge j b) = 0) (c : Chain j E) (hc : ChainIn X c)
    (zc : IsCycle c) : q (act j (H.curry 0) c) = q (act j (H.curry 1) c) := by
  have hd : ChainIn Y (drag H j c) := by
    refine carry (drag H j) c (fun s : Simplex (j+1) F => ∀ x, s x ∈ Y) ?_
    intro s hs
    rw [drag_one]
    exact prism_inside (fun p => hH (time p.2) (hc s hs p.1))
  rw [← sub_eq_zero, ← map_sub, ← drag_edge H c zc]
  exact hq _ hd
end HodgeMove
end

noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix Module Metric

namespace Degen
variable {n p q t l : ℕ} {X : Set (HSpace n)}

lemma deficient (A : Matrix (Fin p) (Fin t) ℂ) :
    A.rank < t ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = 0 := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at h
  have h' : A.rank < t ↔ finrank ℂ A.mulVecLin.ker ≠ 0 := by
    unfold Matrix.rank
    omega
  rw [h', ne_eq, Submodule.finrank_eq_zero, ← ne_eq, Submodule.ne_bot_iff]
  simp only [LinearMap.mem_ker, mulVecLin_apply, and_comm]

lemma evalDeficient (A : Matrix (Fin p) (Fin q) ℂ)
    (S : HChartSpace t →L[ℂ] HChartSpace q) :
    (A * Matrix.of (fun i j => S (Pi.single j 1) i)).rank < t ↔
      ∃ v, v ≠ 0 ∧ A *ᵥ S v = 0 := by
  have e : Matrix.of (fun i j => S (Pi.single j 1) i) =
      LinearMap.toMatrix' S.toLinearMap := by
    ext i j
    exact (LinearMap.toMatrix'_apply _ i j).symm
  rw [e, deficient]
  simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    ContinuousLinearMap.coe_coe]
end Degen
end
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363294
open OMA.S_wp_hodge_conjecture Set Filter Topology
noncomputable section
-- Projector lemmas adapted from @longvvy, OMA #363294.
lemma projPt_denom_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

lemma projPt_denom_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [projPt_denom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (projPt_denom_pos hz))
lemma eval_smul {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : (∏ i : Fin (n + 1), (c * z i) ^ d i) = c ^ e * ∏ i : Fin (n + 1), (z i) ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring
end
noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix Module
namespace PosForm
abbrev V (n q : ℕ) := HChartSpace (n+1) →L[ℂ] HChartSpace q
abbrev Param (n t q : ℕ) := HChartSpace (n+1) →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q
abbrev Pol (n p q : ℕ) := Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ
variable {n p q t r l : ℕ}
def space (n q r : ℕ) : Set (V n q → ℝ) :=
  {Q | ∃ (p : ℕ) (B : V n q →ₗ[ℂ] HChartSpace p) (a : ℝ),
    0 < a ∧ finrank ℂ B.range = r ∧ ∀ v, Q v = a * ∑ i, ‖B v i‖ ^ 2}

def regular (S : Param n t q) : Set (V n q → ℝ) :=
  {Q | ∀ w, w ≠ 0 → Q (S.flip w) ≠ 0}

def A (M : Pol n p q) (z : HChartSpace (n+1)) := Matrix.of fun i j => MvPolynomial.eval z (M i j)
def col (x : HSpace n) (j : Fin (n+1)) : HChartSpace (n+1) := fun i => x (i,j)

def form (M : Pol n p q) (x : HSpace n) (v : V n q) : ℝ :=
  ∑ j, ∑ i, ‖(A M (col x j) *ᵥ v (col x j)) i‖ ^ 2

lemma jointly (M : Pol n p q) :
    Continuous (fun a : HSpace n × V n q => form M a.1 a.2) := by
  have ca : Continuous (A M) := continuous_matrix fun i j => MvPolynomial.continuous_eval _
  have cc (j) : Continuous (fun a : HSpace n × V n q => col a.1 j) := by unfold col; fun_prop
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i |>.comp ((ca.comp (cc j)).matrix_mulVec
      (continuous_snd.clm_apply (cc j)))).norm).pow 2

def classify (M : Pol n p q) : C(HSpace n,V n q → ℝ) :=
  ⟨form M, continuous_pi fun v => (jointly M).comp (f := fun x : HSpace n => (x,v)) (continuous_id.prodMk continuous_const)⟩

lemma form_lift (M : Pol n p q) (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    {z : HChartSpace (n+1)} (hz : z ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : V n q,
      form M (projPt z) v = a * ∑ i, ‖(A M z *ᵥ v z) i‖ ^ 2 := by
  let b := fun j => star (z j) / (∑ i, z i * star (z i))
  have e (j) : col (projPt z) j = b j • z := by
    ext i
    simp only [col,projPt,b,Pi.smul_apply,smul_eq_mul]
    ring
  have h (j) : A M (b j • z) = b j ^ (l+1) • A M z := by
    ext a c
    exact eval_smul (hm a c) _ _
  refine ⟨∑ j, ‖b j ^ (l+1) * b j‖ ^ 2,?_,?_⟩
  · obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hz
    have hb : b j ≠ 0 := div_ne_zero (star_ne_zero.mpr hj) (projPt_denom_ne_zero hz)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ j,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hb) hb))⟩
  intro v
  unfold form
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,e,h,map_smul,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,norm_smul,mul_pow]

lemma classify_space (M : Pol n p q) (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    {z : HChartSpace (n+1)} (hz : z ≠ 0) (hr : (A M z).rank = r) :
    classify M (projPt z) ∈ space n q r := by
  let L : V n q →ₗ[ℂ] HChartSpace q :=
    { toFun := fun v => v z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Surjective L := by
    obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ z (norm_ne_zero_iff.mpr hz)
    intro v
    refine ⟨f.smulRight (((‖z‖ : ℝ) : ℂ)⁻¹ • v),?_⟩
    change f z • _ = v
    rw [hf]; exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) v
  obtain ⟨a,ha,he⟩ := form_lift M hm hz
  refine ⟨p,(A M z).mulVecLin.comp L,a,ha,?_,he⟩
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hL)]
  exact hr

lemma precomp {Q : V n q → ℝ} (h : Q ∈ space n q r) {g : V n q →L[ℂ] V n q}
    (hg : Function.Surjective g) : Q ∘ g ∈ space n q r := by
  obtain ⟨p,B,a,ha,hB,he⟩ := h
  refine ⟨p,B.comp g.toLinearMap,a,ha,?_,fun v => he (g v)⟩
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hg)]
  exact hB
end PosForm
end
noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix Module
namespace PosForm

theorem nearby {P F V : Type} [TopologicalSpace P]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (f : P → F →L[ℂ] V) (hf : Continuous f)
    (S : P) (hs : Function.Injective (f S)) :
    ∃ U : Set P, IsOpen U ∧ S ∈ U ∧
    ∀ T ∈ U, ∃ g : C(unitInterval,V →L[ℂ] V),
      g 0 = 1 ∧ (∀ v, g 1 (f S v) = f T v) ∧ ∀ t, Function.Surjective (g t) := by
  obtain ⟨L,hL⟩ := (f S).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hs)
  let D := fun T => (f S - f T).comp L.toContinuousLinearMap
  have cd : Continuous D := (continuous_const.sub hf).clm_comp continuous_const
  refine ⟨{T | ‖D T‖ < 1},isOpen_lt cd.norm continuous_const,?_,?_⟩
  · simp [D]
  intro T hT
  change ‖D T‖ < 1 at hT
  refine ⟨⟨fun t => 1 - ((t : ℝ) : ℂ) • D T, by fun_prop⟩,?_,?_,?_⟩
  · simp
  · intro v
    have h : L.toContinuousLinearMap (f S v) = v := DFunLike.congr_fun hL v
    change f S v - ((1 : ℝ) : ℂ) • (f S - f T) (L.toContinuousLinearMap (f S v)) = _
    rw [h,Complex.ofReal_one,one_smul]
    exact sub_sub_cancel (f S v) (f T v)
  intro t
  have ht : ‖((t : ℝ) : ℂ) • D T‖ < 1 := by
    rw [norm_smul,Complex.norm_real, Real.norm_of_nonneg (unitInterval.nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (unitInterval.le_one t)) hT
  let := FiniteDimensional.complete ℂ V
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp (Units.oneSub _ ht).isUnit).2
end PosForm
end
noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix Module
namespace PosForm
variable {n p q t r l : ℕ} {X : Set (HSpace n)}

def bad (X : Set (HSpace n)) (M : Pol n p q) (T : Param n t q) :=
  {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧ (A M z * Matrix.of (fun i j => T z (Pi.single j 1) i)).rank < t}

lemma regular_of_good (hx : ProjAlg n X) (M : Pol n p q)
    (hm : ∀ i j, (M i j).IsHomogeneous (l+1)) (T : Param n t q) :
    MapsTo (classify M) (X \ bad X M T) (regular T) := by
  rintro x ⟨xX,xW⟩ v hv
  obtain ⟨_,_,he⟩ := hx
  obtain ⟨z,hz,rfl,_⟩ := (he x).mp xX
  obtain ⟨a,ha,eq⟩ := form_lift M hm hz
  have ne : A M z *ᵥ T z v ≠ 0 :=
    fun h => xW ⟨xX,z,hz,rfl,(Degen.evalDeficient (A M z) (T z)).mpr ⟨v,hv,h⟩⟩
  obtain ⟨i,hi⟩ : ∃ i, (A M z *ᵥ T z v) i ≠ 0 := Function.ne_iff.mp ne
  change form M (projPt z) (T.flip v) ≠ 0
  rw [eq]
  exact (mul_pos ha (Finset.sum_pos' (fun k _ => sq_nonneg ‖(A M z *ᵥ T z v) k‖)
    ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩)).ne'

lemma maps (hx : ProjAlg n X) (M : Pol n p q)
    (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    (hr : ∀ z, z ≠ 0 → projPt z ∈ X → (A M z).rank = r) :
    MapsTo (classify M) X (space n q r) := by
  intro x h
  obtain ⟨_,_,he⟩ := hx
  obtain ⟨z,hz,rfl,_⟩ := (he x).mp h
  exact classify_space M hm hz (hr _ hz h)

theorem uniform (hx : ProjAlg n X) (M : Pol n p q)
    (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    (hr : ∀ z, z ≠ 0 → projPt z ∈ X → (A M z).rank = r)
    (S : Param n t q) (hs : Function.Injective S.flip) :
    ∃ U : Set (Param n t q), IsOpen U ∧ S ∈ U ∧
    ∀ T ∈ U, ∃ H : C(unitInterval × HSpace n,V n q → ℝ),
      (∀ i, MapsTo (fun x => H (i,x)) X (space n q r)) ∧
      H.curry 0 = classify M ∧
      MapsTo (H.curry 1) (X \ bad X M T) (space n q r ∩ regular S) := by
  obtain ⟨U,ho,hs,h⟩ := nearby (fun T : Param n t q => T.flip) (ContinuousLinearMap.flipₗᵢ ℂ _ _ _).continuous S hs
  refine ⟨U,ho,hs,?_⟩
  intro T hT
  obtain ⟨g,h0,h1,hg⟩ := h _ hT
  let H : C(unitInterval × HSpace n,V n q → ℝ) :=
    ⟨fun a v => form M a.2 (g a.1 v), continuous_pi fun v =>
      (jointly M).comp (f := fun a : unitInterval × HSpace n => (a.2,g a.1 v))
        (continuous_snd.prodMk ((g.continuous.comp continuous_fst).clm_apply continuous_const))⟩
  have hH : ∀ i, MapsTo (fun x => H (i,x)) X (space n q r) :=
    fun i _ h => precomp (maps hx M hm hr h) (hg i)
  refine ⟨H,hH,?_,?_⟩
  · ext x v
    change form M x (g 0 v) = form M x v
    rw [h0]; rfl
  intro x xX
  refine ⟨hH 1 xX.1,?_⟩
  intro v hv
  change form M x (g 1 (S.flip v)) ≠ 0
  rw [h1]
  exact regular_of_good hx M hm T xX v hv
end PosForm
end
noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix Module HodgeMove
namespace PosForm
variable {n p q t r l j : ℕ} {X : Set (HSpace n)}

/-- The pullback of one relative cohomology class of the rank-r cone,
    for a single t-frame, vanishes on cycles avoiding every nearby rank-drop locus. -/
theorem incidence (hx : ProjAlg n X) (M : Pol n p q)
    (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    (hr : ∀ z, z ≠ 0 → projPt z ∈ X → (A M z).rank = r)
    (S : Param n t q) (hs : Function.Injective S.flip)
    (L : Module.Dual ℚ (Chain j (V n q → ℝ)))
    (cl : ∀ b, ChainIn (space n q r) b → L (boundary j b) = 0)
    (hz : ∀ c, ChainIn (space n q r ∩ regular S) c → IsCycle c → L c = 0) :
    let D := L.comp (act j (classify M))
    (∀ b, ChainIn X b → D (boundary j b) = 0) ∧
    ∃ U : Set (Param n t q), IsOpen U ∧ S ∈ U ∧
    ∀ T ∈ U, ∀ c, ChainIn (X \ bad X M T) c → IsCycle c → D c = 0 := by
  intro D
  constructor
  · intro b hb
    unfold D
    rw [LinearMap.comp_apply,act_boundary]
    exact cl _ (act_in _ (maps hx M hm hr) b hb)
  obtain ⟨U,ho,hS,hU⟩ := uniform hx M hm hr S hs
  refine ⟨U,ho,hS,?_⟩
  intro T hT c hc zc
  obtain ⟨H,hH,h0,h1⟩ := hU _ hT
  have h : ChainIn X c := fun s h x => (hc s h x).1
  change L (act j (classify M) c) = 0
  rw [← h0,transport H hH L cl c h zc]
  exact hz _ (act_in _ h1 c hc) (act_cycle _ c zc)
end PosForm
end

open OMA.S_wp_hodge_conjecture Set Matrix Module
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n X hx p q t l r h M D A V Y hm hr S L hs cl tr f hf
  have eq : f = PosForm.classify M := by
    ext x v
    exact hf x v
  subst f
  exact PosForm.incidence hx M hm hr S hs L cl tr
