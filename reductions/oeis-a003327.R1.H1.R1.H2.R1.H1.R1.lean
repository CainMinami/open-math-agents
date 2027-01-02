import OMAReductions.R_oeis_a003327_R1_H1_R1_H2_R1
import Mathlib

/-! The sum of the centers is divisible by three in this class. In sum
and difference coordinates, completing one square leaves a bounded search
over h, w, d followed by a signed square root and linear congruences. -/
namespace OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1

open Int

def H1 : Prop :=
  ∀ m k u v : ℤ,
    let s := m+k
    let t := m-k
    let w := u+v
    let d := u-v
    4*(m^3+k^3+3*(m*u^2+k*v^2)) =
      s^3+3*s*(t^2+w^2+d^2)+6*t*w*d

def H2 : Prop :=
  ∀ s t w d z : ℤ, 0 < s → z = s*t+w*d →
    ∀ N : ℤ, (4*N = s^3+3*s*(t^2+w^2+d^2)+6*t*w*d ↔
      3*((s^2-w^2)*(s^2-d^2)-z^2) = 4*s*(s^3-N))

def H3 : Prop :=
  ∀ s t w d : ℤ, 2 ∣ s+t → 2 ∣ w+d →
    0 ≤ w+d → w+d < s+t → 0 ≤ w-d → w-d < s-t →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧ s = (m:ℤ)+k ∧ t = (m:ℤ)-k ∧
      w = (u:ℤ)+v ∧ d = (u:ℤ)-v

def H4 : Prop :=
  ∀ N : ℕ, 7373170280034 < 6*N →
    (∀ q d : ℕ, 1 < d → 6*N = q*d^3 → q ≤ 7373170279850) →
    ∃ h w d z : ℤ, 0 < h ∧
      let s := 3*h
      let t := (z-w*d)/s
      s^3 ≤ 12*(N:ℤ) ∧ 3*(N:ℤ) < 4*s^3 ∧
      2 ∣ w+d ∧ 0 ≤ w+d ∧ 0 ≤ w-d ∧ w+d < s+t ∧ w-d < s-t ∧
      s ∣ z-w*d ∧ 2 ∣ s+t ∧
      (s^2-w^2)*(s^2-d^2) = z^2 + 4*h*(s^3-3*N)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a003327_R1_H1_R1_H2_R1.H1 := by
  intro hf hs hr hw n h₀ _ h₂ hn hl
  let N := n/6
  have he : n = 6*N := by unfold N; omega
  obtain ⟨h,w,d,z,hp,hh⟩ := hw N (by omega) (by rw [← he]; exact hn)
  let s := 3*h
  let t := (z-w*d)/s
  obtain ⟨_,_,hwd,ha,hc,hb,hd,hdiv,hst,hq⟩ := hh
  have hz : z = s*t+w*d := by
    have e : s*t = z-w*d := Int.mul_ediv_cancel_of_dvd hdiv
    omega
  obtain ⟨m,k,u,v,hu,hv,es,et,ew,ed⟩ := hr s t w d hst hwd ha hb hc hd
  refine ⟨m,k,u,v,hu,hv,?_⟩
  have eq : 3*((s^2-w^2)*(s^2-d^2)-z^2) = 4*s*(s^3-3*N) := by
    unfold s
    linear_combination 3*hq
  have e := (hs s t w d z (by unfold s; omega) hz (3*N)).mpr eq
  rw [es,et,ew,ed] at e
  have hu' : 3*(N:ℤ) = (m:ℤ)^3 + (k:ℤ)^3 + 3*((m:ℤ)*u^2+(k:ℤ)*v^2) := by
    linarith only [e,hf m k u v]
  rw [show n/2 = 3*N by omega]
  exact_mod_cast hu'

end OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H1_R1
