import OMAStatements.S_mo_299088_c2
import Mathlib

/-
Idea. Three-generated subgroups metabelian gives that [a,b] and [a,c] commute. Expanding this for a product a a'
in the first slot gives that [[a,b],[c,d]] is invariant under rotation of b, c, d. Together with
[y,x] = [x,y]⁻¹ this forces the double commutator to equal its own inverse.
-/

namespace P299088
open scoped commutatorElement
open OMA.S_mo_299088_c2

private lemma base {G : Type} [Group G] (h : NearlyMetabelian 3 G) (a b c : G) :
    Commute ⁅a, b⁆ ⁅a, c⁆ := by
  classical
  let s : Finset G := {a, b, c}
  have hs : ∀ g ∈ s, g ∈ Subgroup.closure (s : Set G) := fun g hg => Subgroup.subset_closure hg
  have := h s Finset.card_le_three
      ⟨a, hs a (by simp [s])⟩ ⟨b, hs b (by simp [s])⟩ ⟨a, hs a (by simp [s])⟩ ⟨c, hs c (by simp [s])⟩
  have h2 := congrArg Subtype.val this
  exact commutatorElement_eq_one_iff_commute.mp (by simpa [commutatorElement_def] using h2)

private lemma sw {G : Type} [Group G] (a b : G) : ⁅b, a⁆ = ⁅a, b⁆⁻¹ := (commutatorElement_inv a b).symm

private lemma alg {G : Type} [Group G] (x y p q : G) (h1 : Commute x y) (h2 : Commute p q)
    (h3 : Commute (p * x) (q * y)) : ⁅x, q⁆ = q * ⁅p⁻¹, y⁆ * q⁻¹ := by
  have e : p * x * (q * y) = q * y * (p * x) := h3
  have e1 : x * q * y = p⁻¹ * q * y * p * x := by
    calc x * q * y = p⁻¹ * (p * x * (q * y)) := by group
      _ = p⁻¹ * (q * y * (p * x)) := by rw [e]
      _ = _ := by group
  have e2 : p⁻¹ * q = q * p⁻¹ := (h2.inv_left).eq
  have e3 : x⁻¹ * y⁻¹ = y⁻¹ * x⁻¹ := (h1.inv_inv).eq
  calc ⁅x, q⁆ = x * q * y * (y⁻¹ * x⁻¹) * q⁻¹ := by rw [commutatorElement_def]; group
    _ = p⁻¹ * q * y * p * x * (x⁻¹ * y⁻¹) * q⁻¹ := by rw [e1, e3]
    _ = q * p⁻¹ * y * p * x * (x⁻¹ * y⁻¹) * q⁻¹ := by rw [e2]
    _ = _ := by rw [commutatorElement_def]; group

private lemma rot {G : Type} [Group G] (h : NearlyMetabelian 3 G) (a b c d : G) :
    ⁅⁅a, b⁆, ⁅c, d⁆⁆ = ⁅⁅a, c⁆, ⁅d, b⁆⁆ := by
  have h3 : Commute (⁅c, a⁆ * ⁅a, b⁆) (⁅c, d⁆ * ⁅d, b⁆) := by
    have k := base h (b⁻¹ * c) a d
    have k1 : ∀ t : G, ⁅c, t⁆ * ⁅t, b⁆ = b * ⁅b⁻¹ * c, t⁆ * b⁻¹ := by
      intro t; simp only [commutatorElement_def]; group
    rw [k1, k1]
    have k2 := congrArg (fun t => b * t * b⁻¹) k.eq
    show _ = _
    calc _ = b * (⁅b⁻¹ * c, a⁆ * ⁅b⁻¹ * c, d⁆) * b⁻¹ := by group
      _ = _ := k2
      _ = _ := by group
  have h1 : Commute ⁅a, b⁆ ⁅d, b⁆ := by
    rw [sw b a, sw b d]; exact (base h b a d).inv_inv
  have k := alg _ _ _ _ h1 (base h c a d) h3
  rw [commutatorElement_inv] at k
  have c1 : Commute ⁅c, d⁆ ⁅a, c⁆ := by rw [sw c a]; exact (base h c d a).inv_right
  have c2 : Commute ⁅c, d⁆ ⁅d, b⁆ := by rw [sw d c]; exact (base h d c b).inv_left
  have c3 : Commute ⁅c, d⁆ ⁅⁅a, c⁆, ⁅d, b⁆⁆ := by
    rw [commutatorElement_def ⁅a, c⁆]
    exact ((c1.mul_right c2).mul_right c1.inv_right).mul_right c2.inv_right
  rw [k, c3.eq, mul_inv_cancel_right]

private lemma sq {G : Type} [Group G] (h : NearlyMetabelian 3 G) (a b c d : G) :
    ⁅⁅a, b⁆, ⁅c, d⁆⁆ ^ 2 = 1 := by
  have r1 := rot h a b c d
  have r2 : ⁅⁅a, b⁆, ⁅c, d⁆⁆⁻¹ = ⁅⁅a, c⁆⁻¹, ⁅d, b⁆⁻¹⁆ := by
    rw [commutatorElement_inv, commutatorElement_inv, commutatorElement_inv]
    exact rot h c d a b
  have c1 : Commute ⁅a, c⁆ ⁅⁅a, b⁆, ⁅c, d⁆⁆ := by
    have k1 := base h a c b
    have k2 : Commute ⁅a, c⁆ ⁅c, d⁆ := by rw [sw c a]; exact (base h c a d).inv_left
    rw [commutatorElement_def ⁅a, b⁆]
    exact ((k1.mul_right k2).mul_right k1.inv_right).mul_right k2.inv_right
  have c2 : Commute ⁅d, b⁆ ⁅⁅a, b⁆, ⁅c, d⁆⁆ := by
    have k1 : Commute ⁅d, b⁆ ⁅a, b⁆ := by rw [sw b d, sw b a]; exact (base h b d a).inv_inv
    have k2 : Commute ⁅d, b⁆ ⁅c, d⁆ := by rw [sw d c]; exact (base h d b c).inv_right
    rw [commutatorElement_def ⁅a, b⁆]
    exact ((k1.mul_right k2).mul_right k1.inv_right).mul_right k2.inv_right
  generalize ⁅⁅a, b⁆, ⁅c, d⁆⁆ = T at *
  generalize ⁅a, c⁆ = u at *
  generalize ⁅d, b⁆ = v at *
  have e : T⁻¹ = T := by
    have c3 : T * (v * u) = (v * u) * T := ((c2.mul_left c1).eq).symm
    calc T⁻¹ = (v * u)⁻¹ * (⁅u, v⁆ * (v * u)) := by
          rw [r2]; simp only [commutatorElement_def]; group
      _ = (v * u)⁻¹ * (T * (v * u)) := by rw [← r1]
      _ = T := by rw [c3]; group
  rw [pow_two]; nth_rewrite 1 [← e]; exact inv_mul_cancel T

private lemma ser {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (h : ∀ a b c d : G, ⁅⁅a, b⁆, ⁅c, d⁆⁆ ∈ N) : derivedSeries G 2 ≤ N := by
  let f := QuotientGroup.mk' N
  have hf : ∀ p q : G, ⁅p, q⁆ ∈ N ↔ Commute (f p) (f q) := by
    intro p q
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).symm
  have key : ∀ S : Subgroup G, (∀ a b : G, ⁅a, b⁆ ∈ S) → derivedSeries G 1 ≤ S := by
    intro S hS
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro a _ b _; exact hS a b
  rw [derivedSeries_succ, Subgroup.commutator_le]
  have s1 : ∀ c d : G, ∀ p ∈ derivedSeries G 1, ⁅p, ⁅c, d⁆⁆ ∈ N := by
    intro c d p hp
    have := key ((Subgroup.centralizer {f ⁅c, d⁆}).comap f) (by
      intro a b
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      exact ((hf _ _).1 (h a b c d)).eq) hp
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff] at this
    exact (hf _ _).2 this
  intro p hp q hq
  have := key ((Subgroup.centralizer {f p}).comap f) (by
      intro a b
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      exact ((hf _ _).1 (s1 a b p hp)).eq.symm) hq
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff] at this
  exact (hf _ _).2 (Commute.symm this)

end P299088

theorem OMA.solution : type_of% @OMA.S_mo_299088_c2.main := by
  intro G _ h
  refine ⟨fun a b c d => ⟨P299088.sq h a b c d, P299088.rot h a b c d⟩, ?_, ?_⟩
  · intro N hN hs
    exact P299088.ser N fun a b c d => hs _ (by rw [P299088.sq h]; exact N.one_mem)
  · intro hs a b c d
    exact hs _ (P299088.sq h a b c d)
