import OMAStatements.S_mo_54173_c2
import Mathlib

open OMA.S_mo_54173_c2

namespace OMA.P_mo_54173_c2

private lemma sum_vertex_incidences {n : ℕ} (V : Finset (Fin n))
    (S : Finset (Finset (Fin n))) (k : ℕ)
    (hcard : ∀ s ∈ S, s.card = k) (hsub : ∀ s ∈ S, s ⊆ V) :
    ∑ v ∈ V, (S.filter fun s => v ∈ s).card = k * S.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ s ∈ S, (∑ v ∈ V, if v ∈ s then 1 else 0) = k := by
    intro s hs
    rw [← Finset.card_filter]
    have hfilt : V.filter (fun v => v ∈ s) = s := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv => hsub s hs hv
    rw [hfilt, hcard s hs]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma faces_eq_two_mul_tetra {n : ℕ} (T : Finset (Finset (Fin n)))
    (ht4 : ∀ t ∈ T, t.card = 4)
    (hface2 : ∀ f ∈ faces T, (T.filter fun t => f ⊆ t).card = 2) :
    (faces T).card = 2 * T.card := by
  have hlhs : ∑ f ∈ faces T, (T.filter fun t => f ⊆ t).card = 2 * (faces T).card := by
    rw [Finset.sum_congr rfl hface2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs : ∑ f ∈ faces T, (T.filter fun t => f ⊆ t).card = 4 * T.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ T, (∑ f ∈ faces T, if f ⊆ t then 1 else 0) = 4 := by
      intro t ht
      rw [← Finset.card_filter]
      have hfilt : (faces T).filter (fun f => f ⊆ t) = t.powersetCard 3 := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_powersetCard, faces, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨t', _, hf'⟩, hft⟩
          exact ⟨hft, hf'.2⟩
        · rintro ⟨hft, hf3⟩
          exact ⟨⟨t, ht, hft, hf3⟩, hft⟩
      rw [hfilt, Finset.card_powersetCard, ht4 t ht]
      decide
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end OMA.P_mo_54173_c2

open OMA.P_mo_54173_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_54173_c2.main := by
  intro n T ht4 hface2 hlink
  have hF : (faces T).card = 2 * T.card := faces_eq_two_mul_tetra T ht4 hface2
  have hsubT : ∀ t ∈ T, t ⊆ verts T := fun t ht v hv =>
    Finset.mem_biUnion.mpr ⟨t, ht, hv⟩
  have hsubF : ∀ f ∈ faces T, f ⊆ verts T := by
    intro f hf v hv
    obtain ⟨t, ht, hft⟩ := Finset.mem_biUnion.mp hf
    exact hsubT t ht ((Finset.mem_powersetCard.mp hft).1 hv)
  have hsubE : ∀ e ∈ edges T, e ⊆ verts T := by
    intro e he v hv
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    exact hsubT t ht ((Finset.mem_powersetCard.mp het).1 hv)
  have hcardF : ∀ f ∈ faces T, f.card = 3 := by
    intro f hf
    obtain ⟨t, _, hft⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_powersetCard.mp hft).2
  have hcardE : ∀ e ∈ edges T, e.card = 2 := by
    intro e he
    obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp het).2
  have hsumE := sum_vertex_incidences (verts T) (edges T) 2 hcardE hsubE
  have hsumF := sum_vertex_incidences (verts T) (faces T) 3 hcardF hsubF
  have hsumT := sum_vertex_incidences (verts T) T 4 ht4 hsubT
  have hsumLink : ∑ v ∈ verts T,
      ((((edges T).filter fun e => v ∈ e).card : ℤ) -
        (((faces T).filter fun f => v ∈ f).card : ℤ) +
        ((T.filter fun t => v ∈ t).card : ℤ)) = 2 * (verts T).card := by
    rw [Finset.sum_congr rfl hlink, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsumLink
  have hE' : (∑ v ∈ verts T, (((edges T).filter fun e => v ∈ e).card : ℤ)) =
      2 * ((edges T).card : ℤ) := by exact_mod_cast hsumE
  have hF' : (∑ v ∈ verts T, (((faces T).filter fun f => v ∈ f).card : ℤ)) =
      3 * ((faces T).card : ℤ) := by exact_mod_cast hsumF
  have hT' : (∑ v ∈ verts T, ((T.filter fun t => v ∈ t).card : ℤ)) =
      4 * (T.card : ℤ) := by exact_mod_cast hsumT
  rw [hE', hF', hT'] at hsumLink
  refine ⟨hF, by omega, by omega⟩
