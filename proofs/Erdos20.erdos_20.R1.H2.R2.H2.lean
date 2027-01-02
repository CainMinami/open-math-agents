import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R2.H2 := by
  classical
  intro r n m t N hN hm ht W hW
  let B (p : Fin t × Fin n) : Fin N := Fin.castLE ht (finProdFinEquiv p)
  let e (u : Fin t → W) (x : Fin N) : Fin N :=
    if h : x.val < t * n then
      let p := finProdFinEquiv.symm (⟨x, h⟩ : Fin (t * n))
      Fin.castLE hm ((u p.1).val p.2)
    else ⟨0, hN⟩
  have Q (u b j) : e u (B (b, j)) = Fin.castLE hm ((u b).val j) := by
    simp only [e, B, Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
  have inj : Function.Injective e := fun u v h => funext fun b => Subtype.ext <| funext fun j =>
    Fin.castLE_injective hm <| by rw [← Q, ← Q, h]
  refine ⟨Finset.univ.image e, ?_, fun v hv hsun a c => ?_⟩
  · simp [Finset.card_image_of_injective _ inj]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    choose u hu using hv
    obtain rfl : v = fun i => e (u i) := (funext hu).symm
    refine congrArg e (funext fun b => Subtype.ext ?_)
    refine hW (fun i => (u i b).val) (fun i => (u i b).property) (fun j => ?_) a c
    simpa only [Q, (Fin.castLE_injective hm).eq_iff, Function.Injective] using hsun (B (b, j))
