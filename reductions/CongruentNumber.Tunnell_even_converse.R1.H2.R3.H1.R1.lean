import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3
import Mathlib

-- Reduction CongruentNumber.Tunnell_even_converse.R1.H2.R3.H1.R1 of step CongruentNumber.Tunnell_even_converse.R1.H2.R3.H1
-- Credit: @nut109 (with central-value winding framework adapted from @ysanatomic's merged Tunnell_even development)

/-
# Splitting Tunnell's Even Central-Value Vanishing into Negative-Sign, Mellin, and Winding-Square Steps

For even squarefree `n = 2 * d` (`d` odd squarefree):
- When `d % 4 = 3` (`n % 8 = 6`), `H1` constructs an entire continuation `L` of `E_{2d}.LSeries`
  vanishing at `s = 1` via the shifted conductor-64 eta twist and `Gamma_0(2)` Fricke reflection.
- When `d % 4 = 1` (`n % 8 = 2`), `H2` supplies an entire continuation `L` satisfying the Mellin
  winding formula `Real.sqrt (8 * d) * L 1 = W d * C` (`C ≠ 0`), and `H3` gives the winding-square
  identity `W d = P d ^ 2`.
- Below we prove the elementary lattice bijection `P d = 2 * |C (2 * d)| - |D (2 * d)|`, so
  `2 * |C n| = |D n|` forces `P d = 0`, `W d = 0`, and therefore `L 1 = 0`.
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3_H1_R1

open Finset Polynomial

private lemma sq_bound {a b c : ℤ} {N : ℕ} (h : a ^ 2 + b ^ 2 + c ^ 2 = (N : ℤ)) :
    a ∈ Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) ∧
    b ∈ Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) ∧
    c ∈ Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) := by
  have ha : a ^ 2 ≤ (N : ℤ) := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hb : b ^ 2 ≤ (N : ℤ) := by nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : c ^ 2 ≤ (N : ℤ) := by nlinarith [sq_nonneg a, sq_nonneg b]
  refine ⟨mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
          mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
          mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma shellPeriod_eq_two_C_sub_D (d : ℕ) (hd : d % 4 = 1) :
    let b := Icc (-((2 * d : ℕ) : ℤ) - 1) (((2 * d : ℕ) : ℤ) + 1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = ((2 * d : ℕ) : ℤ))
    (((s.filter (fun v => v.1 % 4 = v.2.1 % 4 ∧ v.2.2 % 8 = 0)).card : ℤ) -
      (s.filter (fun v => v.1 % 4 = v.2.1 % 4 ∧ v.2.2 % 4 = 0 ∧
        (v.1 + v.2.1 + 2 * (v.2.2 / 4)) % 4 = 0)).card) =
    2 * ((CongruentNumber.C (2 * d)).ncard : ℤ) - ((CongruentNumber.D (2 * d)).ncard : ℤ) := by
  dsimp only
  set b := Icc (-((2 * d : ℕ) : ℤ) - 1) (((2 * d : ℕ) : ℤ) + 1)
  set s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = ((2 * d : ℕ) : ℤ))
  set S1 := s.filter (fun v => v.1 % 4 = v.2.1 % 4 ∧ v.2.2 % 8 = 0)
  set S2 := s.filter (fun v => v.1 % 4 = v.2.1 % 4 ∧ v.2.2 % 4 = 0 ∧
    (v.1 + v.2.1 + 2 * (v.2.2 / 4)) % 4 = 0)
  set S := s.filter (fun v => v.1 % 4 = v.2.1 % 4 ∧ v.2.2 % 4 = 0)
  have hodd_xy : ∀ v ∈ S, v.1 % 2 = 1 ∧ v.2.1 % 2 = 1 := by
    intro v hv
    have hs : v ∈ s := (mem_filter.mp hv).1
    have heq : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = ((2 * d : ℕ) : ℤ) := (mem_filter.mp hs).2
    have h4 : v.2.2 % 4 = 0 := (mem_filter.mp hv).2.2
    have h12 : v.1 % 4 = v.2.1 % 4 := (mem_filter.mp hv).2.1
    obtain ⟨q, hq⟩ : 4 ∣ v.2.2 := Int.dvd_of_emod_eq_zero h4
    have hmod8 : (v.1 ^ 2 + v.2.1 ^ 2) % 8 = 2 := by
      have : v.1 ^ 2 + v.2.1 ^ 2 = 2 * (d : ℤ) - 16 * q ^ 2 := by
        rw [hq] at heq; push_cast at heq; linarith
      omega
    by_cases h0 : v.1 % 2 = 0
    · obtain ⟨a, ha⟩ : 2 ∣ v.1 := Int.dvd_of_emod_eq_zero h0
      obtain ⟨b', hb'⟩ : 2 ∣ v.2.1 := Int.dvd_of_emod_eq_zero (by omega)
      have : (v.1 ^ 2 + v.2.1 ^ 2) % 4 = 0 := by rw [ha, hb']; ring_nf; omega
      omega
    · omega
  have hdisj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro v hv1 hv2
    have hvS : v ∈ S := mem_filter.mpr ⟨(mem_filter.mp hv1).1, (mem_filter.mp hv1).2.1,
      by have := (mem_filter.mp hv1).2.2; omega⟩
    have ho := hodd_xy v hvS
    have h12 := (mem_filter.mp hv1).2.1
    have h8 := (mem_filter.mp hv1).2.2
    have hsum := (mem_filter.mp hv2).2.2.2
    omega
  have hunion : S1 ∪ S2 = S := by
    ext v
    simp only [mem_union, mem_filter, S1, S2, S]
    constructor
    · rintro (⟨hs, h12, h8⟩ | ⟨hs, h12, h4, _⟩)
      · exact ⟨hs, h12, by omega⟩
      · exact ⟨hs, h12, h4⟩
    · rintro ⟨hs, h12, h4⟩
      have hvS : v ∈ S := mem_filter.mpr ⟨hs, h12, h4⟩
      have ho := hodd_xy v hvS
      by_cases h8 : v.2.2 % 8 = 0
      · exact Or.inl ⟨hs, h12, h8⟩
      · exact Or.inr ⟨hs, h12, h4, by omega⟩
  have hcard_S : S.card = S1.card + S2.card := by
    rw [← hunion, card_union_of_disjoint hdisj]
  have hC_card : (CongruentNumber.C (2 * d)).ncard = S1.card := by
    let g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun v => ((v.1 - v.2.1) / 4, (v.1 + v.2.1) / 2, v.2.2 / 8)
    have hC_eq : CongruentNumber.C (2 * d) = (S1.image g : Set (ℤ × ℤ × ℤ)) := by
      ext ⟨x, y, z⟩
      simp only [CongruentNumber.C, Set.mem_ofPred_eq, mem_coe, mem_image]
      constructor
      · intro heq
        have heq' : (y + 2 * x) ^ 2 + (y - 2 * x) ^ 2 + (8 * z) ^ 2 = ((2 * d : ℕ) : ℤ) := by
          push_cast at heq ⊢; linarith
        have hbd := sq_bound heq'
        refine ⟨(y + 2 * x, y - 2 * x, 8 * z), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hbd.1, mem_product.mpr ⟨hbd.2.1, hbd.2.2⟩⟩, heq'⟩, ?_, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
        · simp only [g, Prod.mk.injEq]
          refine ⟨by omega, by omega, by omega⟩
      · rintro ⟨⟨a, b', c⟩, hv1, hgv⟩
        have hs := (mem_filter.mp hv1).1
        have heq : a ^ 2 + b' ^ 2 + c ^ 2 = ((2 * d : ℕ) : ℤ) := (mem_filter.mp hs).2
        have h12 : a % 4 = b' % 4 := (mem_filter.mp hv1).2.1
        have h8 : c % 8 = 0 := (mem_filter.mp hv1).2.2
        simp only [g, Prod.mk.injEq] at hgv
        obtain ⟨hx, hy, hz⟩ := hgv
        have ha : a = y + 2 * x := by omega
        have hb' : b' = y - 2 * x := by omega
        have hc : c = 8 * z := by omega
        rw [ha, hb', hc] at heq
        push_cast at heq ⊢
        linarith
    rw [hC_eq, Set.ncard_coe_finset]
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    have hu12 := (mem_filter.mp hu).2.1
    have hu8 := (mem_filter.mp hu).2.2
    have hv12 := (mem_filter.mp hv).2.1
    have hv8 := (mem_filter.mp hv).2.2
    simp only [g, Prod.mk.injEq] at huv
    ext <;> omega
  have hD_card : (CongruentNumber.D (2 * d)).ncard = S.card := by
    let g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun v => ((v.1 - v.2.1) / 4, (v.1 + v.2.1) / 2, v.2.2 / 4)
    have hD_eq : CongruentNumber.D (2 * d) = (S.image g : Set (ℤ × ℤ × ℤ)) := by
      ext ⟨x, y, z⟩
      simp only [CongruentNumber.D, Set.mem_ofPred_eq, mem_coe, mem_image]
      constructor
      · intro heq
        have heq' : (y + 2 * x) ^ 2 + (y - 2 * x) ^ 2 + (4 * z) ^ 2 = ((2 * d : ℕ) : ℤ) := by
          push_cast at heq ⊢; linarith
        have hbd := sq_bound heq'
        refine ⟨(y + 2 * x, y - 2 * x, 4 * z), ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hbd.1, mem_product.mpr ⟨hbd.2.1, hbd.2.2⟩⟩, heq'⟩, ?_, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
        · simp only [g, Prod.mk.injEq]
          refine ⟨by omega, by omega, by omega⟩
      · rintro ⟨⟨a, b', c⟩, hvS, hgv⟩
        have hs := (mem_filter.mp hvS).1
        have heq : a ^ 2 + b' ^ 2 + c ^ 2 = ((2 * d : ℕ) : ℤ) := (mem_filter.mp hs).2
        have h12 : a % 4 = b' % 4 := (mem_filter.mp hvS).2.1
        have h4 : c % 4 = 0 := (mem_filter.mp hvS).2.2
        simp only [g, Prod.mk.injEq] at hgv
        obtain ⟨hx, hy, hz⟩ := hgv
        have ha : a = y + 2 * x := by omega
        have hb' : b' = y - 2 * x := by omega
        have hc : c = 4 * z := by omega
        rw [ha, hb', hc] at heq
        push_cast at heq ⊢
        linarith
    rw [hD_eq, Set.ncard_coe_finset]
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    have hu12 := (mem_filter.mp hu).2.1
    have hu4 := (mem_filter.mp hu).2.2
    have hv12 := (mem_filter.mp hv).2.1
    have hv4 := (mem_filter.mp hv).2.2
    simp only [g, Prod.mk.injEq] at huv
    ext <;> omega
  rw [hC_card, hD_card, hcard_S]
  push_cast
  ring

def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 4 = 3 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(((2 * d : ℕ) : ℚ) ^ 2), 0⟩
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 2 < s.re → L s = E.LSeries s) ∧ L 1 = 0

def H2 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
      rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
        1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let w (d j : ℕ) : ℤ := if Odd j then jacobiSym (2*d:ℕ) j else 0
  let W (d : ℕ) (hd : 0<d) : ℤ :=
    haveI : NeZero (4*(2*d)) := ⟨by omega⟩
    let c (j : ℕ) : ℤ[X] := (X^(16*d-j)-X^j)*X^(4*d)
    let R := c (2*d)*∏ k∈range (4*d-1),c (k+1)
    let G := ∑ j : ZMod (4*(2*d)), C (w d j.val)*X^(2*j.val)
    (if (G-R) %ₘ cyclotomic (16*d) ℤ = 0 then 1 else -1)*
      ∑ j : ZMod (4*(2*d)), w d j.val*(S (2*d) j.val (2*d)).re
  ∃ C : ℂ, C≠0 ∧ ∀ d : ℕ, Squarefree d → (hd : d%4=1) →
    let E : WeierstrassCurve ℚ := ⟨0,0,0,-(((2*d:ℕ):ℚ)^2),0⟩
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 2<s.re → L s=E.LSeries s) ∧
      (Real.sqrt (8*d):ℂ)*L 1=(W d (by omega):ℂ)*C

def H3 : Prop :=
  let i : GaussianInt := ⟨0,1⟩
  let rot (k : ℤ) := if k%4=0 then 1 else if k%4=1 then i else if k%4=2 then -1 else -i
  let S := Nat.rec (motive:=fun _ => ℤ → ℕ → GaussianInt) (fun _ _ => 1)
    (fun _ f a n => let r := a.bmod n
      rot (a.bdiv n)*(if r=0 then 1 else if 2*r=-(n:ℤ) then 1-i else
        1-f (if 0≤r then -(n:ℤ) else (n:ℤ)) (2*r.natAbs)))
  let w (d j : ℕ) : ℤ := if Odd j then jacobiSym (2*d:ℕ) j else 0
  let W (d : ℕ) (hd : 0<d) : ℤ :=
    haveI : NeZero (4*(2*d)) := ⟨by omega⟩
    let c (j : ℕ) : ℤ[X] := (X^(16*d-j)-X^j)*X^(4*d)
    let R := c (2*d)*∏ k∈range (4*d-1),c (k+1)
    let G := ∑ j : ZMod (4*(2*d)), C (w d j.val)*X^(2*j.val)
    (if (G-R) %ₘ cyclotomic (16*d) ℤ = 0 then 1 else -1)*
      ∑ j : ZMod (4*(2*d)), w d j.val*(S (2*d) j.val (2*d)).re
  let P (d : ℕ) : ℤ :=
    let b := Icc (-((2*d:ℕ):ℤ)-1) (((2*d:ℕ):ℤ)+1)
    let s := (b ×ˢ (b ×ˢ b)).filter (fun v => v.1^2+v.2.1^2+v.2.2^2=((2*d:ℕ):ℤ))
    ((s.filter (fun v => v.1%4=v.2.1%4 ∧ v.2.2%8=0)).card:ℤ)-
      (s.filter (fun v => v.1%4=v.2.1%4 ∧ v.2.2%4=0 ∧
        (v.1+v.2.1+2*(v.2.2/4))%4=0)).card
  ∀ d : ℕ, Squarefree d → (hd : d%4=1) → W d (by omega)=P d^2

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3.H1 := by
  intro hneg hpos hsq n _ hsf heven hcount
  obtain ⟨d, hd_eq⟩ := even_iff_two_dvd.mp heven
  have hsd : Squarefree d := hsf.squarefree_of_dvd (hd_eq ▸ dvd_mul_left d 2)
  have hd_odd : Odd d := by
    by_contra h
    have h2d : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
    have h4 : 2 * 2 ∣ n := by
      obtain ⟨k, rfl⟩ := h2d
      exact ⟨k, by omega⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two) h4
  have hmod : d % 4 = 1 ∨ d % 4 = 3 := by
    have := Nat.odd_iff.mp hd_odd
    omega
  subst hd_eq
  rcases hmod with hd1 | hd3
  · obtain ⟨C, _, hC⟩ := hpos
    obtain ⟨L, hLdiff, hLser, hLval⟩ := hC d hsd hd1
    have hW := hsq d hsd hd1
    have hP := shellPeriod_eq_two_C_sub_D d hd1
    have hP0 : (2 * ((CongruentNumber.C (2 * d)).ncard : ℤ) - ((CongruentNumber.D (2 * d)).ncard : ℤ)) = 0 := by
      omega
    rw [hP0] at hP
    dsimp only at hW hP hLval
    rw [hP, zero_pow (by decide : 2 ≠ 0)] at hW
    rw [hW, Int.cast_zero, zero_mul] at hLval
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hrt : (Real.sqrt (8 * (d : ℝ)) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    exact ⟨L, hLdiff, hLser, (mul_eq_zero.mp hLval).resolve_left hrt⟩
  · exact hneg d hsd hd3

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R3_H1_R1
