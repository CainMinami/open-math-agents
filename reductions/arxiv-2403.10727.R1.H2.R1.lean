import OMAReductions.R_arxiv_2403_10727_R1

/-!
# From stable factorization to an actual precover

A small family need only cover the maps modulo those factoring through
projectives. One free presentation of the target absorbs all such errors,
regardless of the size of the intermediate projective.
-/

namespace OMA.R_arxiv_2403_10727_R1_H2_R1

open OMA.S_arxiv_2403_10727

/-- A solution set for the stable morphisms to a fixed target. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R],
    (∃ N : ModuleCat.{0} R, IsGorensteinProjective R N ∧
      ∀ n : ℕ, ¬ CategoryTheory.HasProjectiveDimensionLE N n) →
    ∀ (M : Type) [AddCommGroup M] [Module R M],
      ∃ (ι : Type) (G : ι → ModuleCat.{0} R) (u : ∀ i, G i →ₗ[R] M),
        (∀ i, IsGorensteinProjective R (G i)) ∧
        ∀ (X : Type) [AddCommGroup X] [Module R X], IsGorensteinProjective R X →
          ∀ f : X →ₗ[R] M, ∃ (i : ι) (a : X →ₗ[R] G i)
            (P : Type) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Projective R P)
            (b : X →ₗ[R] P) (c : P →ₗ[R] M), f - (u i).comp a = c.comp b

/-- Closure under arbitrary direct sums with a free summand. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] (B ι : Type) (G : ι → ModuleCat.{0} R),
    (∀ i, IsGorensteinProjective R (G i)) →
    IsGorensteinProjective R ((B →₀ R) × DirectSum ι (fun i => G i))

theorem main : H1 → H2 → OMA.R_arxiv_2403_10727_R1.H2 := by
  classical
  intro stable sums R _ hR M _ _
  obtain ⟨ι, G, u, hG, hu⟩ := stable R hR M
  let π := Finsupp.linearCombination R (id : M → M)
  have onto : Function.Surjective π := fun m => ⟨Finsupp.single m 1, by simp [π]⟩
  let U := DirectSum.toModule R ι M u
  refine ⟨_, _, _, sums R M ι G hG, π.coprod U, ?_⟩
  intro X _ _ hX f
  obtain ⟨i, a, P, _, _, _, b, c, he⟩ := hu X hX f
  obtain ⟨t, ht⟩ := Module.projective_lifting_property π c onto
  refine ⟨(t.comp b).prod ((DirectSum.lof R ι (fun j => G j) i).comp a), ?_⟩
  ext x
  have e := LinearMap.congr_fun he x
  have lift := LinearMap.congr_fun ht (b x)
  change π (t (b x)) = c (b x) at lift
  change f x - u i (a x) = c (b x) at e
  change π (t (b x)) + U (DirectSum.lof R ι (fun j => G j) i (a x)) = f x
  unfold U
  rw [DirectSum.toModule_lof, lift, ← e, sub_add_cancel]

end OMA.R_arxiv_2403_10727_R1_H2_R1
