import OMAStatements.S_mo_296109_c2
open OMA.S_mo_296109_c2 Topology
noncomputable section
open scoped Classical
namespace Contraction
variable {V : Type} [PartialOrder V]
abbrev T := Set.Icc (0 : ℝ) 1
lemma ext {x y : Space V} (h : ∀ v, x.wt v = y.wt v) : x = y := by
  cases x
  cases y
  congr 1
  exact funext h

lemma quot : IsQuotientMap (glue (V := V)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨x, s, h⟩
  exact ⟨⟨s, x, h⟩, rfl⟩

lemma cellCont {X : Type} [TopologicalSpace X] (f : X → Space V)
    (s : Chain V) (h : ∀ x, Bary s (f x).wt)
    (hc : ∀ v, Continuous fun x => (f x).wt v) : Continuous f := by
  exact quot.continuous.comp ((continuous_sigmaMk (i := s)).comp
    ((continuous_pi hc).subtype_mk h))

variable (b : V)
def point : Space V :=
  ⟨delta b, ⟨{b}, by simp⟩, by
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · unfold delta
      split <;> norm_num
    · simp at hv
      simp [delta, hv]
    · simp [delta]⟩

def mix (x : V → ℝ) (t : T) (v : V) := (1 - t.val) * x v + t.val * delta b v

def cone (low : ∀ v, b ≤ v) (s : Chain V) : Chain V :=
  ⟨insert b s.val, by
    intro a ha c hc
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inl (low _)
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Or.inr (low _)
    exact s.property a ha c hc⟩

variable (hb : ∀ v, b ≤ v)
include hb in
lemma mix_mem {s : Chain V} {x : V → ℝ} (hx : Bary s x) (t : T) :
    Bary (cone b hb s) (mix b x t) := by
  have hs : ∑ v ∈ insert b s.val, x v = 1 := by
    by_cases h : b ∈ s.val
    · rw [Finset.insert_eq_of_mem h, hx.2.2]
    · rw [Finset.sum_insert h, hx.2.1 b h, zero_add, hx.2.2]
  have hd : ∑ v ∈ insert b s.val, delta b v = 1 := by simp [delta]
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hx.1 v))
      (mul_nonneg t.property.1 ((point b).mem.choose_spec.1 v))
  · change v ∉ insert b s.val at hv
    simp at hv
    simp [mix, delta, hv.1, hx.2.1 v hv.2]
  · simp only [cone, mix, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hd]
    ring

def shrink (hb : ∀ v, b ≤ v) (z : Space V × T) : Space V :=
  ⟨mix b z.1.wt z.2, by
    obtain ⟨s,h⟩ := z.1.mem
    exact ⟨_, mix_mem b hb h z.2⟩⟩

include hb in
lemma cont : Continuous (shrink b hb) := by
  have hc (s : Chain V) :
      Continuous fun z : Cell s × T => shrink b hb (glue ⟨s,z.1⟩,z.2) := by
    apply cellCont _ (cone b hb s) (fun z => mix_mem b hb z.1.property z.2)
    intro v
    change Continuous fun z : Cell s × T => mix b z.1.val z.2 v
    unfold mix
    have ht : Continuous fun z : Cell s × T => z.2.val := continuous_subtype_val.comp continuous_snd
    have hx : Continuous fun z : Cell s × T => z.1.val v := (continuous_apply v).comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  have ht (x : Space V) : Continuous fun t => shrink b hb (x,t) := by
    obtain ⟨⟨s,u⟩,rfl⟩ := quot.surjective x
    exact (hc s).comp (continuous_const.prodMk continuous_id)
  let F : Space V → C(T, Space V) := fun x => ⟨_, ht x⟩
  have hF : Continuous F := by
    rw [quot.continuous_iff, continuous_sigma_iff]
    intro s
    exact (ContinuousMap.curry ⟨_, hc s⟩).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F,hF⟩
end Contraction
namespace Contraction
variable {K L : Type} [Field K] [Field L] [Algebra K L]
lemma unitAct (v : (Vertex K L)) : act 1 v = v := by
  apply Subtype.ext
  change v.val.map (AlgHom.id K L) = _
  ext x
  change (∃ y ∈ v.val, y = x) ↔ x ∈ v.val
  simp
lemma compAct (g h : L ≃ₐ[K] L) (v : (Vertex K L)) : act (g*h) v = act g (act h v) := by
  apply Subtype.ext
  exact (IntermediateField.map_map v.val h.toAlgHom g.toAlgHom).symm
lemma cancel (g : L ≃ₐ[K] L) (v : (Vertex K L)) : act g⁻¹ (act g v) = v := by
  rw [← compAct, inv_mul_cancel, unitAct]
lemma inj (g : L ≃ₐ[K] L) : Function.Injective (act g) :=
  Function.LeftInverse.injective (cancel g)
lemma monoAct (g : L ≃ₐ[K] L) : Monotone (act g) :=
  fun _ _ h => IntermediateField.map_mono g.toAlgHom h
def moved (g : L ≃ₐ[K] L) (s : Chain (Vertex K L)) : Chain (Vertex K L) :=
  ⟨s.val.image (act g), by
    intro a ha b hb
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    exact (s.property v hv w hw).imp (fun h => monoAct g h) (fun h => monoAct g h)⟩
lemma moved_mem (g : L ≃ₐ[K] L) {s : Chain (Vertex K L)} {x : (Vertex K L) → ℝ} (hx : Bary s x) :
    Bary (moved g s) (fun v => x (act g⁻¹ v)) := by
  refine ⟨fun v => hx.1 _, fun v hv => hx.2.1 _ (fun hm => hv ?_), ?_⟩
  · exact Finset.mem_image.mpr ⟨_, hm, by rw [← compAct, mul_inv_cancel, unitAct]⟩
  · unfold moved
    dsimp
    rw [Finset.sum_image (inj g).injOn]
    simp only [cancel]
    exact hx.2.2
def move (g : L ≃ₐ[K] L) (x : Space (Vertex K L)) : Space (Vertex K L) :=
  ⟨fun v => x.wt (act g⁻¹ v), by
    obtain ⟨s,h⟩ := x.mem
    exact ⟨_, moved_mem g h⟩⟩
lemma moveCont (g : L ≃ₐ[K] L) : Continuous (move g) := by
  rw [quot.continuous_iff, continuous_sigma_iff]
  intro s
  apply cellCont _ (moved g s) (fun x => moved_mem g x.property)
  intro v
  exact (continuous_apply (act g⁻¹ v)).comp continuous_subtype_val
end Contraction
open Contraction
theorem OMA.solution : type_of% @OMA.S_mo_296109_c2.main := by
  intro K L _ _ _ _
  let b : Vertex K L := ⟨⊥, by infer_instance⟩
  have hb : ∀ v, b ≤ v := fun v => show (⊥ : IntermediateField K L) ≤ v.val from bot_le
  have fix (g : L ≃ₐ[K] L) : act g b = b :=
    Subtype.ext (IntermediateField.map_bot g.toAlgHom)
  have hd (g : L ≃ₐ[K] L) (v : Vertex K L) : delta b (act g v) = delta b v := by
    have he : act g v = b ↔ v = b := by
      exact ⟨fun h => inj g (h.trans (fix g).symm), fun h => h ▸ fix g⟩
    simp [delta, he]
  refine ⟨b, point b, move, shrink b hb, rfl, rfl, moveCont, ?_, ?_, ?_, ?_,
    cont b hb, ?_, ?_, ?_, ?_⟩
  · intro g x v
    simp [move, cancel]
  · intro x
    apply Contraction.ext
    simp [move, unitAct]
  · intro g h x
    apply Contraction.ext
    simp [move, mul_inv_rev, compAct]
  · intro g
    exact Contraction.ext (hd g⁻¹)
  · intro x
    apply Contraction.ext
    simp [shrink, mix]
  · intro x
    apply Contraction.ext
    simp [shrink, mix, point]
  · intro t
    apply Contraction.ext
    intro v
    change (1 - t.val) * delta b v + t.val * delta b v = delta b v
    ring
  · intro g x t
    apply Contraction.ext
    simp [shrink, mix, move, hd]
