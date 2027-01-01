import OMAStatements.S_mo_191071_c2
import Mathlib

namespace W2_191071

/-- In the well-order of type `κ ≤ ℵ₁`, every initial segment `Iic x` is countable. -/
lemma Iic_countable {κ : Cardinal.{0}} (hκ : κ ≤ Cardinal.aleph 1) (x : κ.ord.ToType) :
    (Set.Iic x).Countable := by
  have h1 : Cardinal.mk (Set.Iio x) < κ := Cardinal.mk_Iio_toType_ord_lt x
  have h2 : (Set.Iio x).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp
      (Cardinal.lt_aleph_one_iff.mp (lt_of_lt_of_le h1 hκ))
  rw [← Set.Iio_insert]
  exact h2.insert x

end W2_191071

open W2_191071 OMA.S_mo_191071_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_191071_c2.main := by
  intro κ hκ hJ
  have hα : Cardinal.mk κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  choose e he using fun x : κ.ord.ToType =>
    (Iic_countable hκ x).exists_eq_range (⟨x, le_refl x⟩ : (Set.Iic x).Nonempty)
  obtain ⟨S, hS, hcl, hcard⟩ :=
    hJ κ.ord.ToType ℕ (fun _ => 1) (fun n v => e (v 0) n) hα
  apply hS
  ext x
  simp only [Set.mem_univ, iff_true]
  by_contra hx
  have hsub : S ⊆ Set.Iio x := by
    intro s hs
    by_contra hsx
    have hsx' : ¬ s < x := hsx
    have hxs : x ∈ Set.Iic s := Set.mem_Iic.mpr (not_lt.mp hsx')
    rw [he s] at hxs
    obtain ⟨n, hn⟩ := hxs
    have hmem := hcl n (fun _ => s) (fun _ => hs)
    rw [hn] at hmem
    exact hx hmem
  have hle := Cardinal.mk_le_mk_of_subset hsub
  have hlt : Cardinal.mk (Set.Iio x) < κ := Cardinal.mk_Iio_toType_ord_lt x
  rw [hcard] at hle
  exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
