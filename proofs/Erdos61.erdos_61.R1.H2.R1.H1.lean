import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1
import Mathlib

-- Step Erdos61.erdos_61.R1.H2.R1.H1: hypothesis H1 of reduction Erdos61.erdos_61.R1.H2.R1
-- Credit: @ryanchard

open Erdos61 SimpleGraph

private lemma dual {m : ℕ} (H : SimpleGraph (Fin m)) (f : ℕ → ℝ)
    (h : IsErdosHajnalLowerBound Hᶜ f) : IsErdosHajnalLowerBound H f := by
  filter_upwards [h] with n hn G hG
  have key := hn Gᶜ (by
    rintro ⟨g, hg⟩
    refine hG ⟨g, ?_⟩
    rw [← compl_compl H, hg, show Gᶜ.comap g = (G.comap g)ᶜ by ext; simp [g.injective.eq_iff],
      compl_compl])
  rw [indepNum_compl, cliqueNum_compl] at key
  exact key.symm

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1.H1 := by
  intro h m H hT hB
  by_cases hm : m < 3
  · obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hB
    refine absurd ?_ hT
    ext x y
    refine ⟨Adj.ne, fun hxy => ?_⟩
    have := Fin.val_ne_of_ne hab.ne
    have := Fin.val_ne_of_ne hxy
    have : x = a ∧ y = b ∨ x = b ∧ y = a := by
      simp only [Fin.ext_iff]
      omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rcases H.connected_or_connected_compl with hc | hc
  · obtain ⟨k, hk⟩ := h m H (by omega) hT hB hc
    exact ⟨1 / (k + 1), by positivity, hk⟩
  · obtain ⟨k, hk⟩ := h m Hᶜ (by omega) (by simpa) (by simpa) hc
    exact ⟨1 / (k + 1), by positivity, dual H _ hk⟩
