import OMAStatements.S_mo_252465_c2
import Mathlib

namespace MO252465Aux

variable {G : Type} [CommGroup G] [IsCyclic G] [Finite G]

lemma range_eq_ker (d : ℕ) :
    (powMonoidHom d : G →* G).range =
      (powMonoidHom (Nat.card G / (Nat.card G).gcd d) : G →* G).ker := by
  set n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  have hdvd : n / n.gcd d ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n d)
  have hle : (powMonoidHom d : G →* G).range ≤
      (powMonoidHom (n / n.gcd d) : G →* G).ker := by
    rintro _ ⟨g, rfl⟩
    simp only [MonoidHom.mem_ker, powMonoidHom_apply]
    rw [← pow_mul]
    have : d * (n / n.gcd d) = n * (d / n.gcd d) := by
      rw [← Nat.mul_div_assoc d (Nat.gcd_dvd_left n d), mul_comm d n,
        Nat.mul_div_assoc _ (Nat.gcd_dvd_right n d)]
    rw [this, pow_mul, pow_card_eq_one', one_pow]
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range]
  rw [Nat.gcd_eq_right hdvd]

lemma mem_range_iff (d : ℕ) (h : G) :
    (∃ g : G, g ^ d = h) ↔ h ^ (Nat.card G / (Nat.card G).gcd d) = 1 := by
  have := congrArg (h ∈ ·) (range_eq_ker (G := G) d)
  simp only [MonoidHom.mem_range, powMonoidHom_apply, MonoidHom.mem_ker, eq_iff_iff] at this
  exact this

lemma card_fiber (d : ℕ) (h g : G) (hg : g ^ d = h) :
    Nat.card {x : G // x ^ d = h} = (Nat.card G).gcd d := by
  rw [← IsCyclic.card_powMonoidHom_ker]
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨x.1 * g⁻¹, by simp [MonoidHom.mem_ker, mul_pow, x.2, hg]⟩
      invFun := fun y => ⟨y.1 * g, by
        have := y.2; simp only [MonoidHom.mem_ker, powMonoidHom_apply] at this
        rw [mul_pow, this, one_mul, hg]⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }

lemma surj_iff (d : ℕ) :
    (∀ h : G, ∃ g : G, g ^ d = h) ↔ (Nat.card G).gcd d = 1 := by
  constructor
  · intro H
    have htop : (powMonoidHom d : G →* G).range = ⊤ := by
      rw [eq_top_iff]; intro h _; obtain ⟨g, hg⟩ := H h; exact ⟨g, hg⟩
    have hc := IsCyclic.card_powMonoidHom_range G d
    rw [htop, Subgroup.card_top] at hc
    have hn : 0 < Nat.card G := Nat.card_pos
    have hg0 : 0 < (Nat.card G).gcd d := Nat.gcd_pos_of_pos_left _ hn
    have : Nat.card G / (Nat.card G).gcd d * (Nat.card G).gcd d = Nat.card G :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    rw [← hc] at this
    have h2 : Nat.card G * (Nat.card G).gcd d = Nat.card G * 1 := by rw [mul_one]; exact this
    exact Nat.eq_of_mul_eq_mul_left hn h2
  · intro H h
    rw [mem_range_iff, H, Nat.div_one, pow_card_eq_one']

end MO252465Aux

theorem OMA.solution : type_of% @OMA.S_mo_252465_c2.main := by
  intro p hp d
  have := Fact.mk hp
  have hc : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨fun h => ?_, fun h ⟨g, hg⟩ => ?_, ?_⟩
  · rw [MO252465Aux.mem_range_iff, hc]
  · rw [MO252465Aux.card_fiber d h g hg, hc]
  · rw [MO252465Aux.surj_iff, hc]
