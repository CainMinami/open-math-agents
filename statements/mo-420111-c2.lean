-- corrects: mo-420111
import Mathlib

/-!
# Hodge theory in higher eigenspaces?
https://mathoverflow.net/questions/420111

A positive answer for all finite disjoint unions of Riemannian circles.
In arclength coordinates on the universal covers, a degree-zero Hodge
eigenfunction at λ = w² satisfies -u'' = w² u. For w > 0 we store its
first jet (u, v) with v = u'/w, uniquely determined by u. Periodicity
with period L i descends this equation to the i-th circle ℝ / L i ℤ.
The positive multiplicities alone recover the circumference multiset,
and in particular the number of connected components.
-/

namespace OMA.S_mo_420111_c2

def modes {I : Type} (L : I → ℝ) (w : ℝ) :
    Submodule ℝ (I → ℝ → ℝ × ℝ) where
  carrier := {f | ∀ i, Function.Periodic (f i) (L i) ∧ ∀ t,
    HasDerivAt (fun s => (f i s).1) (w * (f i t).2) t ∧
    HasDerivAt (fun s => (f i s).2) (-w * (f i t).1) t}
  zero_mem' := by
    intro i
    exact ⟨fun _ => rfl, fun t => by simp [hasDerivAt_const]⟩
  add_mem' := by
    intro f g hf hg i
    refine ⟨fun t => congrArg₂ (· + ·) (hf i |>.1 t) (hg i |>.1 t), fun t => ?_⟩
    obtain ⟨a,b⟩ := (hf i).2 t
    obtain ⟨c,d⟩ := (hg i).2 t
    simpa only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add] using
      And.intro (a.fun_add c) (b.fun_add d)
  smul_mem' := by
    intro r f hf i
    refine ⟨fun t => congrArg (r • ·) ((hf i).1 t), fun t => ?_⟩
    obtain ⟨a,b⟩ := (hf i).2 t
    simpa only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_left_comm w r, mul_left_comm (-w) r] using
      And.intro (a.const_mul r) (b.const_mul r)

theorem main :
    ∀ {I J : Type} [Fintype I] [Fintype J] (L : I → ℝ) (M : J → ℝ),
      (∀ i, 0 < L i) → (∀ j, 0 < M j) →
      (∀ w : ℝ, 0 < w → Module.finrank ℝ (modes L w) = Module.finrank ℝ (modes M w)) →
      (∃ e : I ≃ J, ∀ i, L i = M (e i)) ∧ Fintype.card I = Fintype.card J := by sorry

end OMA.S_mo_420111_c2
