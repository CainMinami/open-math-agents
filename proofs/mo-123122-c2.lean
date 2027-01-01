import OMAStatements.S_mo_123122_c2
import Mathlib

namespace W123122
open Polynomial

/-- `f(x²)` is of the form `g(x) g(-x)`. -/
def InS (f : ℚ[X]) : Prop := ∃ g : ℚ[X], f.comp (X ^ 2) = g * g.comp (-X)

theorem iota_eq (f : ℚ[X]) : f.comp (X ^ 2) = expand ℚ 2 f := rfl

theorem sig_iota (f : ℚ[X]) : (f.comp (X ^ 2)).comp (-X) = f.comp (X ^ 2) := by
  rw [comp_assoc]; simp

theorem even_desc (h : ℚ[X]) (hh : h.comp (-X) = h) : ∃ r : ℚ[X], h = r.comp (X ^ 2) := by
  refine ⟨contract 2 h, ?_⟩
  rw [iota_eq]
  ext n
  rw [coeff_expand (by norm_num), coeff_contract (by norm_num)]
  split_ifs with hn
  · rw [Nat.div_mul_cancel hn]
  · have h1 : (h.comp (C (-1) * X)).coeff n = h.coeff n := by
      have : (C (-1 : ℚ) * X) = -X := by simp
      rw [this, hh]
    rw [comp_C_mul_X_coeff] at h1
    have hodd : Odd n := Nat.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))
    rw [hodd.neg_one_pow] at h1
    linarith

theorem norm_desc (a : ℚ[X]) : ∃ r : ℚ[X], a * a.comp (-X) = r.comp (X ^ 2) := by
  apply even_desc
  rw [mul_comp, comp_neg_X_comp_neg_X, mul_comm]

theorem iota_inj {a b : ℚ[X]} (h : a.comp (X ^ 2) = b.comp (X ^ 2)) : a = b :=
  expand_injective (by norm_num : 0 < 2) h

theorem iota_ne {a : ℚ[X]} (h : a ≠ 0) : a.comp (X ^ 2) ≠ 0 :=
  fun h0 => h (iota_inj (by simpa using h0))

theorem iota_dvd {r p : ℚ[X]} (h : r.comp (X ^ 2) ∣ p.comp (X ^ 2)) : r ∣ p := by
  by_cases hr : r = 0
  · subst hr
    simp only [zero_comp, zero_dvd_iff] at h
    have : p = 0 := iota_inj (by simpa using h)
    simp [this]
  obtain ⟨m, hm⟩ := h
  have hr' : r.comp (X ^ 2) ≠ 0 := iota_ne hr
  have hm2 : m.comp (-X) = m := by
    have := congrArg (fun q => q.comp (-X)) hm
    simp only [mul_comp, sig_iota] at this
    rw [hm] at this
    exact (mul_left_cancel₀ hr' this).symm
  obtain ⟨m', rfl⟩ := even_desc m hm2
  exact ⟨m', iota_inj (by rw [hm, mul_comp])⟩

theorem unit_comp {u : ℚ[X]} (hu : IsUnit u) : IsUnit (u.comp (X ^ 2)) := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [C_comp]; exact isUnit_C.mpr hc

theorem InS.mul {a b : ℚ[X]} (ha : InS a) (hb : InS b) : InS (a * b) := by
  obtain ⟨g, hg⟩ := ha; obtain ⟨k, hk⟩ := hb
  exact ⟨g * k, by rw [mul_comp, mul_comp, hg, hk]; ring⟩

theorem InS_sq (p : ℚ[X]) : InS (p ^ 2) :=
  ⟨p.comp (X ^ 2), by rw [sig_iota, pow_comp, sq]⟩

theorem InS_C_sq (d : ℚ) : InS (C (d * d)) := ⟨C d, by simp⟩

theorem InS.lc {f : ℚ[X]} (hf : InS f) (h0 : f ≠ 0) :
    IsSquare ((-1) ^ f.natDegree * f.leadingCoeff) := by
  obtain ⟨g, hg⟩ := hf
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact iota_ne h0 (by simpa using hg)
  have hd : f.natDegree = g.natDegree := by
    have := congrArg natDegree hg
    rw [natDegree_comp, natDegree_mul hg0 (comp_neg_X_eq_zero_iff.not.mpr hg0), natDegree_comp,
      natDegree_X_pow, natDegree_neg, natDegree_X] at this
    omega
  have hl : f.leadingCoeff = g.leadingCoeff * ((-1) ^ g.natDegree * g.leadingCoeff) := by
    have := congrArg leadingCoeff hg
    rw [leadingCoeff_mul, comp_neg_X_leadingCoeff_eq, leadingCoeff_comp (by simp)] at this
    simpa using this
  refine ⟨g.leadingCoeff, ?_⟩
  rw [hl, hd]
  have : ((-1 : ℚ) ^ g.natDegree) * (-1) ^ g.natDegree = 1 := by rw [← mul_pow]; simp
  linear_combination (g.leadingCoeff * g.leadingCoeff) * this

theorem split_case {p : ℚ[X]} (hp : Irreducible p) (hn : ¬ Irreducible (p.comp (X ^ 2))) :
    ∃ u : ℚ[X], IsUnit u ∧ InS (u * p) := by
  have hnu : ¬ IsUnit (p.comp (X ^ 2)) := by
    intro hu
    have h1 : natDegree (p.comp (X ^ 2)) = 0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_comp, natDegree_X_pow] at h1
    have := hp.natDegree_pos
    omega
  rw [irreducible_iff] at hn
  push Not at hn
  obtain ⟨a, b, hab, hau, hbu⟩ := hn hnu
  obtain ⟨r, hr⟩ := norm_desc a
  obtain ⟨s, hs⟩ := norm_desc b
  have key : a.comp (-X) * b.comp (-X) = a * b := by
    have := sig_iota p
    rwa [hab, mul_comp] at this
  have hrs : r * s = p ^ 2 := by
    apply iota_inj
    rw [mul_comp, ← hr, ← hs, pow_comp, hab]
    linear_combination (a * b) * key
  have ru : ¬ IsUnit r := by
    intro hu
    apply hau
    have := unit_comp hu
    rw [← hr] at this
    exact isUnit_of_mul_isUnit_left this
  have su : ¬ IsUnit s := by
    intro hu
    apply hbu
    have := unit_comp hu
    rw [← hs] at this
    exact isUnit_of_mul_isUnit_left this
  have hd : p ∣ r * s := by rw [hrs]; exact dvd_pow_self p two_ne_zero
  have hp0 := hp.ne_zero
  rcases hp.prime.dvd_or_dvd hd with ⟨r', rfl⟩ | ⟨s', rfl⟩
  · have h2 : p = r' * s := by
      apply mul_left_cancel₀ hp0; rw [← mul_assoc, hrs, sq]
    rcases hp.isUnit_or_isUnit h2 with h3 | h3
    · exact ⟨r', h3, ⟨a, by rw [mul_comm r' p, hr]⟩⟩
    · exact absurd h3 su
  · have h2 : p = r * s' := by
      apply mul_left_cancel₀ hp0; rw [mul_left_comm, hrs, sq]
    rcases hp.isUnit_or_isUnit h2 with h3 | h3
    · exact absurd h3 ru
    · exact ⟨s', h3, ⟨b, by rw [mul_comm s' p, hs]⟩⟩

theorem even_mult {f p : ℚ[X]} (hf : InS f) (h0 : f ≠ 0)
    (hP : Irreducible (p.comp (X ^ 2))) : Even (multiplicity p f) := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨P, hPdef⟩ : ∃ P, P = p.comp (X ^ 2) := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hPp : Prime P := hP.prime
  have hF0 : f.comp (X ^ 2) ≠ 0 := iota_ne h0
  have e1 : multiplicity p f = multiplicity P (f.comp (X ^ 2)) := by
    apply multiplicity_eq_of_emultiplicity_eq
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨m.comp (X ^ 2), by rw [mul_comp, pow_comp, hPdef]⟩
    · intro h; apply iota_dvd; rwa [pow_comp, ← hPdef]
  have sP : ∀ n, (P ^ n).comp (-X) = P ^ n := fun n => by rw [pow_comp, hPdef, sig_iota]
  have sdvd : ∀ {a b : ℚ[X]}, a ∣ b → a.comp (-X) ∣ b.comp (-X) := by
    rintro a b ⟨m, rfl⟩; exact ⟨m.comp (-X), mul_comp _ _ _⟩
  have e2 : multiplicity P (g.comp (-X)) = multiplicity P g := by
    apply multiplicity_eq_of_emultiplicity_eq
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    constructor
    · intro h; have := sdvd h; rwa [sP, comp_neg_X_comp_neg_X] at this
    · intro h; have := sdvd h; rwa [sP] at this
  have e3 : multiplicity P (f.comp (X ^ 2)) = multiplicity P g + multiplicity P (g.comp (-X)) := by
    rw [hg]
    exact multiplicity_mul hPp (FiniteMultiplicity.of_prime_left hPp (by rw [← hg]; exact hF0))
  rw [e1, e3, e2]; exact ⟨_, rfl⟩

theorem multp {q a b : ℚ[X]} (hq : Irreducible q) (h : a * b ≠ 0) :
    multiplicity q (a * b) = multiplicity q a + multiplicity q b :=
  multiplicity_mul hq.prime (FiniteMultiplicity.of_prime_left hq.prime h)

theorem build : ∀ n : ℕ, ∀ f : ℚ[X], f ≠ 0 → f.natDegree < n →
    (∀ p : ℚ[X], Irreducible p → Irreducible (p.comp (X ^ 2)) → Even (multiplicity p f)) →
    ∃ u : ℚ[X], IsUnit u ∧ InS (u * f) := by
  intro n
  induction n with
  | zero => intro f _ hd; omega
  | succ n ih =>
    intro f h0 hd hc
    by_cases hu : IsUnit f
    · obtain ⟨w, rfl⟩ := hu
      exact ⟨((w⁻¹ : (ℚ[X])ˣ) : ℚ[X]), (w⁻¹).isUnit, by rw [Units.inv_mul]; exact ⟨1, by simp⟩⟩
    obtain ⟨p, hp, h, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    have hp0 := hp.ne_zero
    have hh0 : h ≠ 0 := right_ne_zero_of_mul h0
    have hdeg : (p * h).natDegree = p.natDegree + h.natDegree := natDegree_mul hp0 hh0
    have hpd := hp.natDegree_pos
    by_cases hI : Irreducible (p.comp (X ^ 2))
    · have hev := hc p hp hI
      have hpos : 0 < multiplicity p (p * h) := multiplicity_pos_of_dvd (dvd_mul_right p h)
      obtain ⟨h', rfl⟩ : p ∣ h := by
        have h2 : p ^ 2 ∣ p * h :=
          pow_dvd_of_le_multiplicity (by obtain ⟨k, hk⟩ := hev; omega)
        rw [sq] at h2; exact (mul_dvd_mul_iff_left hp0).mp h2
      have hh'0 : h' ≠ 0 := right_ne_zero_of_mul hh0
      have hdeg' : (p * h').natDegree = p.natDegree + h'.natDegree := natDegree_mul hp0 hh'0
      have hc' : ∀ q : ℚ[X], Irreducible q → Irreducible (q.comp (X ^ 2)) →
          Even (multiplicity q h') := by
        intro q hq hqI
        have h3 := hc q hq hqI
        rw [← mul_assoc, multp hq (by rwa [mul_assoc]), ← sq] at h3
        by_cases hqp : q ∣ p
        · have hass : Associated q p := hq.associated_of_dvd hp hqp
          rw [multiplicity_eq_of_associated_left hass.symm,
            multiplicity_pow_self_of_prime hp.prime 2, Nat.even_add] at h3
          exact h3.mp even_two
        · have h4 : multiplicity q (p ^ 2) = 0 :=
            multiplicity_eq_zero.mpr (fun hd => hqp (hq.prime.dvd_of_dvd_pow hd))
          rwa [h4, zero_add] at h3
      obtain ⟨u, hu1, hu2⟩ := ih h' hh'0 (by omega) hc'
      refine ⟨u, hu1, ?_⟩
      have h5 := (InS_sq p).mul hu2
      rwa [show u * (p * (p * h')) = p ^ 2 * (u * h') by ring]
    · obtain ⟨v, hv1, hv2⟩ := split_case hp hI
      have hc' : ∀ q : ℚ[X], Irreducible q → Irreducible (q.comp (X ^ 2)) →
          Even (multiplicity q h) := by
        intro q hq hqI
        have h3 := hc q hq hqI
        rw [multp hq h0] at h3
        have hqp : ¬ q ∣ p := by
          intro hd
          obtain ⟨w, hw⟩ := hq.associated_of_dvd hp hd
          apply hI
          rw [← hw, mul_comp]
          exact (irreducible_mul_isUnit (unit_comp w.isUnit)).mpr hqI
        rwa [multiplicity_eq_zero.mpr hqp, zero_add] at h3
      obtain ⟨u, hu1, hu2⟩ := ih h hh0 (by omega) hc'
      refine ⟨v * u, hv1.mul hu1, ?_⟩
      have h5 := hv2.mul hu2
      rwa [show v * u * (p * h) = v * p * (u * h) by ring]

end W123122

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_123122_c2.main := by
  intro f h0
  constructor
  · intro hf
    exact ⟨W123122.InS.lc hf h0, fun p _ hP => W123122.even_mult hf h0 hP⟩
  · rintro ⟨hsq, hc⟩
    obtain ⟨u, hu, hS⟩ := W123122.build (f.natDegree + 1) f h0 (Nat.lt_succ_self _) hc
    obtain ⟨c, hcu, rfl⟩ := Polynomial.isUnit_iff.mp hu
    have hc0 : c ≠ 0 := hcu.ne_zero
    have hl := W123122.InS.lc hS (mul_ne_zero (by simpa using hc0) h0)
    rw [natDegree_C_mul hc0, leadingCoeff_mul, leadingCoeff_C] at hl
    obtain ⟨x, hx⟩ := hl
    obtain ⟨y, hy⟩ := hsq
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [h0] at hy
    have hxy : x * x = c * (y * y) := by linear_combination c * hy - hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [hc0, hy0] at hxy
    have hcinv : c⁻¹ = (y / x) * (y / x) := by
      rw [div_mul_div_comm, hxy]; field_simp
    have h6 := (W123122.InS_C_sq (y / x)).mul hS
    rw [← hcinv, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul] at h6
    exact h6
