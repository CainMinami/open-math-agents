import OMAStatements.S_mo_92455_c2
import Mathlib

namespace MO92455

open OMA.S_mo_92455_c2

variable {K : Type} [TopologicalSpace K] {a b : K}

/-- the wedge of two copies of `K`, `b` of the first glued to `a` of the second -/
abbrev W (a b : K) := {z : K × K // z.2 = a ∨ z.1 = b}

def i0 (a b : K) : C(K, W a b) := ⟨fun x => ⟨(x, a), Or.inl rfl⟩, by fun_prop⟩
def i1 (a b : K) : C(K, W a b) := ⟨fun x => ⟨(b, x), Or.inr rfl⟩, by fun_prop⟩

/-- universal property of the wedge -/
lemma glue [T1Space K] {X : Type} [TopologicalSpace X] (p q : C(K, X)) (h : p b = q a) :
    ∃ f : C(W a b, X), f.comp (i0 a b) = p ∧ f.comp (i1 a b) = q := by
  classical
  let g : W a b → X := fun z => if z.1.2 = a then p z.1.1 else q z.1.2
  have g0 : ∀ z : W a b, z.1.2 = a → g z = p z.1.1 := fun z hz => if_pos hz
  have g1 : ∀ z : W a b, z.1.1 = b → g z = q z.1.2 := by
    intro z hz
    by_cases h2 : z.1.2 = a
    · rw [g0 z h2, hz, h2, h]
    · exact if_neg h2
  have c0 : IsClosed {z : W a b | z.1.2 = a} := isClosed_singleton.preimage (by fun_prop : Continuous fun z : W a b => z.1.2)
  have c1 : IsClosed {z : W a b | z.1.1 = b} := isClosed_singleton.preimage (by fun_prop : Continuous fun z : W a b => z.1.1)
  have hg : Continuous g := by
    rw [← continuousOn_univ]
    have hu : (Set.univ : Set (W a b)) = {z | z.1.2 = a} ∪ {z | z.1.1 = b} := by
      ext z; simpa using z.2
    rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ c0 c1
    · exact (Continuous.continuousOn (by fun_prop : Continuous fun z : W a b => p z.1.1)).congr g0
    · exact (Continuous.continuousOn (by fun_prop : Continuous fun z : W a b => q z.1.2)).congr g1
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · ext x; exact g0 (i0 a b x) rfl
  · ext x; exact g1 (i1 a b x) rfl

/-- there is one time at which every concatenation sits at the junction point -/
lemma junction [ConnectedSpace K] [T1Space K] (c : Concat K a b) :
    ∃ t : K, ∀ (X : Type) [TopologicalSpace X] (p q : C(K, X)) (h : p b = q a),
      c.op X p q h t = p b := by
  have hw : i0 a b b = i1 a b a := rfl
  set s := c.op (W a b) (i0 a b) (i1 a b) hw with hs
  have c0 : IsClosed {t : K | (s t).1.2 = a} := isClosed_singleton.preimage (by fun_prop : Continuous fun t => (s t).1.2)
  have c1 : IsClosed {t : K | (s t).1.1 = b} := isClosed_singleton.preimage (by fun_prop : Continuous fun t => (s t).1.1)
  have hpre : IsPreconnected (Set.univ : Set K) := isPreconnected_univ
  obtain ⟨t, -, ht0, ht1⟩ := (isPreconnected_closed_iff.1 hpre) _ _ c0 c1
    (fun t _ => (s t).2)
    ⟨a, trivial, by
      have := c.left (W a b) (i0 a b) (i1 a b) hw
      show (s a).1.2 = a
      rw [hs, this]; rfl⟩
    ⟨b, trivial, by
      have := c.right (W a b) (i0 a b) (i1 a b) hw
      show (s b).1.1 = b
      rw [hs, this]; rfl⟩
  refine ⟨t, fun X _ p q h => ?_⟩
  obtain ⟨f, rfl, rfl⟩ := glue p q h
  have := c.natural (W a b) X f (i0 a b) (i1 a b) hw
  rw [← this]
  show f (s t) = f (i0 a b b)
  congr 1
  exact Subtype.ext (Prod.ext ht1 ht0)

lemma nogo [ConnectedSpace K] [T1Space K] (hab : a ≠ b) (c : Concat K a b) : ¬ c.Assoc := by
  intro H
  obtain ⟨t, ht⟩ := junction c
  have h := H K (ContinuousMap.const K a) (ContinuousMap.id K) (ContinuousMap.const K b) rfl rfl
  have h' := DFunLike.congr_fun h t
  rw [ht, ht] at h'
  have e := c.right K (ContinuousMap.const K a) (ContinuousMap.id K) rfl
  exact hab (h'.symm.trans e)

def two : Concat Bool false true where
  op X _ p q _ := ⟨fun i => if i then q true else p false, continuous_of_discreteTopology⟩
  left X _ p q h := by simp
  right X _ p q h := by simp
  natural X Y _ _ f p q h := by ext i; cases i <;> simp

end MO92455

theorem OMA.solution : type_of% @OMA.S_mo_92455_c2.main := by
  refine ⟨fun K _ _ _ a b hab c => MO92455.nogo hab c, fun c => ?_, MO92455.two, ?_⟩
  · have : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
    exact MO92455.nogo (by simp) c
  · intro X _ p q r h h'
    ext i
    cases i <;> simp [MO92455.two]
