import OMAStatements.S_mo_402900_c2
import Mathlib

namespace PrimeBits

theorem excl (p : ℕ) (hp : p.Prime) (m s : ℕ) (hq : (m + s).Prime) (hlt : p < m + s) :
    (m : ZMod p) ≠ -(s : ZMod p) := by
  intro h
  have h0 : ((m + s : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [h, neg_add_cancel]
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h0
  omega

end PrimeBits

theorem OMA.solution : type_of% @OMA.S_mo_402900_c2.main := by
  intro p hp S
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun m s _ hq hlt => PrimeBits.excl p hp m s hq hlt, ?_⟩
  intro hcard m m' hm hm'
  set T := S.image (fun s : ℕ => (s : ZMod p)) with hT
  have notin : ∀ n : ℕ, (∀ s ∈ S, (n + s).Prime ∧ p < n + s) → -(n : ZMod p) ∈ Tᶜ := by
    intro n hn
    rw [Finset.mem_compl, hT, Finset.mem_image]
    rintro ⟨s, hs, hse⟩
    apply PrimeBits.excl p hp n s (hn s hs).1 (hn s hs).2
    rw [hse, neg_neg]
  have hc : Tᶜ.card = 1 := by
    rw [Finset.card_compl, ZMod.card, hcard]
    have := hp.two_le
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hc
  have e1 := notin m hm
  have e2 := notin m' hm'
  rw [hc, Finset.mem_singleton] at e1 e2
  have : (m : ZMod p) = m' := neg_injective (e1.trans e2.symm)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this
