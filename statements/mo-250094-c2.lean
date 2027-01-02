-- corrects: mo-250094
import Mathlib

/-!
# Brauer's Class Number Relation for Prime-Degree Dihedral Extensions

Let `p` be an odd prime and let `L / ℚ` be a Galois number field with Galois group
isomorphic to the dihedral group `D_p` of order `2p`. Let `K ⊂ L` be the non-Galois
subfield of prime degree `p` fixed by a reflection (so `L` is the Galois closure of `K`),
and let `k ⊂ L` be the unique quadratic subfield fixed by the cyclic rotation subgroup `C_p`.

From the Brauer character relation `2 · 1_{D_p} + Ind_1^{D_p}(1) = Ind_{C_p}^{D_p}(1) + 2 · Ind_{C_2}^{D_p}(1)`,
the Dedekind zeta functions satisfy
`ζ_L(s) · ζ_ℚ(s)^2 = ζ_k(s) · ζ_K(s)^2` for `Re(s) > 1`.
Taking residues at `s = 1` via the analytic class number formula yields Brauer's exact
class number–regulator relation between `L`, `k`, and `K`:
`Res_{s=1} ζ_L(s) = Res_{s=1} ζ_k(s) · (Res_{s=1} ζ_K(s))^2`.

Source: https://mathoverflow.net/questions/250094
-/

namespace OMA.S_mo_250094_c2

open NumberField

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
      (e : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p),
      let H_K : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.sr 0))
      let H_k : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (e.symm (DihedralGroup.r 1))
      let K := IntermediateField.fixedField H_K
      let k := IntermediateField.fixedField H_k
      Module.finrank ℚ L = 2 * p ∧
      Module.finrank ℚ K = p ∧
      Module.finrank ℚ k = 2 ∧
      ¬ IsGalois ℚ K ∧
      (∀ s : ℂ, 1 < s.re →
        dedekindZeta L s * (dedekindZeta ℚ s) ^ 2 =
        dedekindZeta k s * (dedekindZeta K s) ^ 2) ∧
      dedekindZeta_residue L = dedekindZeta_residue k * (dedekindZeta_residue K) ^ 2 := by
  sorry

end OMA.S_mo_250094_c2
