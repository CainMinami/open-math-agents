import OMAStatements.S_arxiv_1905_02246_c2
import Mathlib

namespace QuatSelfInv

open Quaternion

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def mkQ (a b c d : F) : ℍ[F] := ⟨a, b, c, d⟩

@[simp] lemma mkQ_re (a b c d : F) : (mkQ a b c d).re = a := rfl
@[simp] lemma mkQ_imI (a b c d : F) : (mkQ a b c d).imI = b := rfl
@[simp] lemma mkQ_imJ (a b c d : F) : (mkQ a b c d).imJ = c := rfl
@[simp] lemma mkQ_imK (a b c d : F) : (mkQ a b c d).imK = d := rfl

lemma ij_ne : mkQ (0 : F) 1 0 0 * mkQ 0 0 1 0 ≠ mkQ 0 0 1 0 * mkQ 0 1 0 0 := by
  intro h
  have := congrArg (fun q : ℍ[F] => q.imK) h
  simp at this
  linarith

/-- Commuting with `q` forces the cross product of imaginary parts to vanish. -/
lemma comm_cross {q x : ℍ[F]} (h : q * x = x * q) :
    q.imJ * x.imK - q.imK * x.imJ = 0 ∧ q.imK * x.imI - q.imI * x.imK = 0 ∧
      q.imI * x.imJ - q.imJ * x.imI = 0 := by
  have h1 := congrArg (fun q : ℍ[F] => q.imI) h
  have h2 := congrArg (fun q : ℍ[F] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[F] => q.imK) h
  simp at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma conj_rel (w1 w2 w3 : F) (x : ℍ[F])
    (hx : w1 * x.imI + w2 * x.imJ + w3 * x.imK = 0) :
    mkQ 0 w1 w2 w3 * x = star x * mkQ 0 w1 w2 w3 ∧
      x * mkQ 0 w1 w2 w3 = mkQ 0 w1 w2 w3 * star x := by
  constructor <;> ext <;> simp <;>
    first | ring1 | linear_combination 2 * hx | linear_combination (-2) * hx

lemma coe_comm (r : F) (d : ℍ[F]) : d * (r : ℍ[F]) = (r : ℍ[F]) * d := by
  ext <;> simp <;> ring

lemma real_comm {x : ℍ[F]} (h1 : x.imI = 0) (h2 : x.imJ = 0) (h3 : x.imK = 0) (d : ℍ[F]) :
    d * x = x * d := by
  ext <;> simp [h1, h2, h3] <;> ring

end QuatSelfInv

open Quaternion QuatSelfInv OMA.S_arxiv_1905_02246_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246_c2.main := by
  intro F _ _ _
  refine ⟨⟨_, _, ij_ne⟩, ?_, ?_⟩
  · refine ⟨Subring.centralizer {mkQ 0 1 0 0}, ?_, ?_⟩
    · intro x hx y hy
      rw [Subring.mem_centralizer_iff] at hx hy
      obtain ⟨-, hx2, hx3⟩ := comm_cross (hx _ rfl)
      obtain ⟨-, hy2, hy3⟩ := comm_cross (hy _ rfl)
      simp at hx2 hx3 hy2 hy3
      ext <;> simp [hx2, hx3, hy2, hy3] <;> ring
    · intro d hd
      rw [Subring.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      have : mkQ (0 : F) 1 0 0 ∈ Subring.centralizer {mkQ (0 : F) 1 0 0} := by
        rw [Subring.mem_centralizer_iff]; intro g hg; rw [Set.mem_singleton_iff] at hg; rw [hg]
      exact (hd _ this).symm
  · intro K ⟨hcomm, hmax⟩ hS
    have hstar : ∀ x ∈ K, star x ∈ K := by
      intro x hx
      rw [Quaternion.star_eq_two_re_sub]
      exact K.sub_mem (hmax _ (fun y _ => (coe_comm _ y).symm)) hx
    -- a non-real element of K
    obtain ⟨q, hqK, hq⟩ : ∃ q ∈ K, ¬ (q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0) := by
      by_contra hne
      push Not at hne
      have hall : ∀ d : ℍ[F], d ∈ K := fun d =>
        hmax d (fun x hx => real_comm (hne x hx).1 (hne x hx).2.1 (hne x hx).2.2 d)
      exact ij_ne (hcomm _ (hall _) _ (hall _))
    have key : ∀ w1 w2 w3 : F, mkQ 0 w1 w2 w3 ≠ 0 →
        (∀ x ∈ K, w1 * x.imI + w2 * x.imJ + w3 * x.imK = 0) → mkQ 0 w1 w2 w3 ∈ K := by
      intro w1 w2 w3 hw0 horth
      apply hS _ hw0
      · intro x hx
        rw [(conj_rel w1 w2 w3 x (horth x hx)).1, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
        exact hstar x hx
      · intro x hx
        rw [mul_assoc, (conj_rel w1 w2 w3 x (horth x hx)).2, ← mul_assoc, inv_mul_cancel₀ hw0,
          one_mul]
        exact hstar x hx
    have hcr : ∀ x ∈ K, q.imJ * x.imK - q.imK * x.imJ = 0 ∧ q.imK * x.imI - q.imI * x.imK = 0 ∧
        q.imI * x.imJ - q.imJ * x.imI = 0 := fun x hx => comm_cross (hcomm q hqK x hx)
    by_cases hjk : q.imJ = 0 ∧ q.imK = 0
    · have hi : q.imI ≠ 0 := fun h => hq ⟨h, hjk.1, hjk.2⟩
      have hw0 : mkQ 0 q.imK 0 (-q.imI) ≠ 0 := by
        intro h; have := congrArg (fun q : ℍ[F] => q.imK) h; simp at this; exact hi this
      have hmem := key _ _ _ hw0 (fun x hx => by
        have := (hcr x hx).2.1; linear_combination this)
      have := (comm_cross (hcomm _ hmem q hqK)).2.1
      simp [hjk.2] at this
      exact hi this
    · have hw0 : mkQ 0 0 (-q.imK) q.imJ ≠ 0 := by
        intro h
        have a := congrArg (fun q : ℍ[F] => q.imJ) h
        have b := congrArg (fun q : ℍ[F] => q.imK) h
        simp at a b; exact hjk ⟨b, a⟩
      have hmem := key _ _ _ hw0 (fun x hx => by
        have := (hcr x hx).1; linear_combination this)
      have := (comm_cross (hcomm _ hmem q hqK)).1
      simp at this
      apply hjk
      constructor <;> nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
