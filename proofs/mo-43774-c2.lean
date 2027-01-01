import OMAStatements.S_mo_43774_c2
/-
# Proof sketch

Let `S(n)` be the set of triples `(x, y, z)`, all integers or all half-integers, with
`2x^2 + y^2 + z^2 = n`, and `T(m)` the set of integer triples `(a, b, c)` with
`a^2 + b^2 + c^2 = m`. Put `g(a, b, c) = (c/2, (a+b)/2, (a-b)/2)`.

1. `g` is injective: `c = 2x`, `a = y + z`, `b = y - z`.
2. `g` maps `T(2n)` into `S(n)`. Since `t^2 ≡ t (mod 2)`, `a^2 + b^2 + c^2 = 2n` forces `a + b + c`
   to be even. If `c` is even, then `a + b` and `a - b` are even and `g(a, b, c)` is integral; if
   `c` is odd, then `a + b` and `a - b` are odd and all three coordinates lie in `ℤ + 1/2`. In both
   cases `2(c/2)^2 + ((a+b)/2)^2 + ((a-b)/2)^2 = (a^2 + b^2 + c^2)/2 = n`.
3. `g` maps `T(2n)` onto `S(n)`: `(x, y, z) ∈ S(n)` is the image of `(y + z, y - z, 2x)`, an integer
   triple in both cases (for `(p + 1/2, q + 1/2, s + 1/2)` it is `(q + s + 1, q - s, 2p + 1)`), and
   `(y + z)^2 + (y - z)^2 + (2x)^2 = 2(2x^2 + y^2 + z^2) = 2n`.
4. `T(m)` is finite, since every coordinate `t` of a point of `T(m)` has `|t| ≤ t^2 ≤ m`. Hence
   `S(n) = g(T(2n))` is finite and `#S(n) = #T(2n)` because `g` is injective.

Prior work: the inverse map `(x, y, z) ↦ (y + z, y - z, 2x)` of `g` is the Bain correspondence
(E. C. Bain, 1924; see https://www.phase-trans.msm.cam.ac.uk/2003/Lattices/bain.html). With norm
`2x^2 + y^2 + z^2` the triples of `S(n)` form the body-centred tetragonal lattice with axis ratio
`√2`, which is the face-centred cubic lattice `D₃ = {(a, b, c) ∈ ℤ^3 : a + b + c even}` (after
doubling the norm). Its theta series has coefficients `r₃(2n)` (OEIS A004015; Conway–Sloane,
SPLAG ch. 4, `D₃ ≅ A₃`; Burrows, Cooper and Schwerdtfeger, arXiv 2105.08922, §2). Gauss's
class-number formula for `r₃` then gives `r(n)` explicitly.
This Lean proof: @mjkang-estrella with Claude Opus 5.5.
-/
namespace OMA_mo_43774_c2_aux
open OMA.S_mo_43774_c2

/-- The map `(a, b, c) ↦ (c/2, (a+b)/2, (a-b)/2)`. -/
def g (w : ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ :=
  ((w.2.2 : ℚ) / 2, ((w.1 : ℚ) + w.2.1) / 2, ((w.1 : ℚ) - w.2.1) / 2)

lemma g_injective : Function.Injective g := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [g, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (c : ℚ) = c' := by linarith
  have e2 : (a : ℚ) = a' := by linarith
  have e3 : (b : ℚ) = b' := by linarith
  have : c = c' := by exact_mod_cast e1
  have : a = a' := by exact_mod_cast e2
  have : b = b' := by exact_mod_cast e3
  subst_vars
  rfl

/-- Parity: if `a^2+b^2+c^2` is even then so is `a+b+c`. -/
lemma parity {a b c n : ℤ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 * n) : ∃ t, a + b + c = 2 * t := by
  obtain ⟨s, hs⟩ := Int.even_mul_pred_self a
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self b
  obtain ⟨u, hu⟩ := Int.even_mul_pred_self c
  have ea : a ^ 2 = a + 2 * s := by linear_combination hs
  have eb : b ^ 2 = b + 2 * t := by linear_combination ht
  have ec : c ^ 2 = c + 2 * u := by linear_combination hu
  exact ⟨n - s - t - u, by linarith⟩

lemma image_eq (n : ℕ) : g '' threeSq (2 * n) = reps n := by
  ext v
  constructor
  · rintro ⟨⟨a, b, c⟩, hw, rfl⟩
    simp only [threeSq, Set.mem_ofPred_eq] at hw
    push_cast at hw
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht⟩ := parity hw
      rcases Int.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
      · left
        obtain ⟨m, hm⟩ : ∃ m, a + b = 2 * m := ⟨t - k, by omega⟩
        refine ⟨k, m, m - b, ?_⟩
        have hk' : (c : ℚ) = k + k := by exact_mod_cast hk
        have hm' : (a : ℚ) + b = 2 * m := by exact_mod_cast hm
        simp only [g, Prod.mk.injEq]
        push_cast
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · right
        obtain ⟨m, hm⟩ : ∃ m, a + b = 2 * m + 1 := ⟨t - k - 1, by omega⟩
        refine ⟨k, m, m - b, ?_⟩
        have hk' : (c : ℚ) = 2 * k + 1 := by exact_mod_cast hk
        have hm' : (a : ℚ) + b = 2 * m + 1 := by exact_mod_cast hm
        simp only [g, Prod.mk.injEq]
        push_cast
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have hq : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 = 2 * (n : ℚ) := by exact_mod_cast hw
      simp only [g]
      linear_combination hq / 2
  · rintro ⟨hv, heq⟩
    rcases hv with ⟨p, q, s, rfl⟩ | ⟨p, q, s, rfl⟩
    · refine ⟨(q + s, q - s, 2 * p), ?_, ?_⟩
      · simp only [threeSq, Set.mem_ofPred_eq]
        simp only at heq
        have : ((q + s : ℤ) : ℚ) ^ 2 + ((q - s : ℤ) : ℚ) ^ 2 + ((2 * p : ℤ) : ℚ) ^ 2
            = ((2 * n : ℕ) : ℚ) := by
          push_cast
          linear_combination 2 * heq
        exact_mod_cast this
      · simp only [g, Prod.mk.injEq]
        push_cast
        refine ⟨?_, ?_, ?_⟩ <;> ring
    · refine ⟨(q + s + 1, q - s, 2 * p + 1), ?_, ?_⟩
      · simp only [threeSq, Set.mem_ofPred_eq]
        simp only at heq
        have : ((q + s + 1 : ℤ) : ℚ) ^ 2 + ((q - s : ℤ) : ℚ) ^ 2 + ((2 * p + 1 : ℤ) : ℚ) ^ 2
            = ((2 * n : ℕ) : ℚ) := by
          push_cast
          linear_combination 2 * heq
        exact_mod_cast this
      · simp only [g, Prod.mk.injEq]
        push_cast
        refine ⟨?_, ?_, ?_⟩ <;> ring

lemma threeSq_finite (m : ℕ) : (threeSq m).Finite := by
  have hsub : threeSq m ⊆ Set.Icc (-(m : ℤ)) m ×ˢ (Set.Icc (-(m : ℤ)) m ×ˢ Set.Icc (-(m : ℤ)) m) := by
    rintro ⟨a, b, c⟩ h
    simp only [threeSq, Set.mem_ofPred_eq] at h
    have ha := Int.le_self_sq a
    have hb := Int.le_self_sq b
    have hc := Int.le_self_sq c
    have ha' := Int.le_self_sq (-a)
    have hb' := Int.le_self_sq (-b)
    have hc' := Int.le_self_sq (-c)
    have h1 := sq_nonneg a
    have h2 := sq_nonneg b
    have h3 := sq_nonneg c
    simp only [neg_sq] at ha' hb' hc'
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  exact ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))).subset hsub

end OMA_mo_43774_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_43774_c2.main := by
  intro n
  have hT := OMA_mo_43774_c2_aux.threeSq_finite (2 * n)
  rw [← OMA_mo_43774_c2_aux.image_eq n]
  exact ⟨hT.image OMA_mo_43774_c2_aux.g, hT,
    Nat.card_image_of_injOn OMA_mo_43774_c2_aux.g_injective.injOn⟩
