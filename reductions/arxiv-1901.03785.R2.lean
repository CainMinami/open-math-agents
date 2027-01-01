import OMAStatements.S_arxiv_1901_03785

/-!
# Two-scale bounds for strict record gaps

Credit: @PythonProgrammer77
Source: https://arxiv.org/abs/1901.03785, Section 4.

We do not estimate the maximal gap, or assume that the set of starts
is infinite. We charge each record to a dyadic scale in either position
or length. If neither scale advances, two comparable gaps must both
beat all gaps ending in an earlier annulus. These are local tests.
Neither gap in the tests has to be a global record.

H1 counts endpoints of such pairs with a shared vertex. H2 counts
endpoints with an intervening gap. Both count the larger endpoint
only once regardless of multiplicity. The earlier comparison annulus
has fixed relative width, even for very long runs of small increases.
-/

namespace OMA.R_arxiv_1901_03785_R2
open Filter

/-- Adjacent large gaps. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : ℝ, 0 < A ∧
    ∀ H : Finset ℕ, H.card = k → 0 ∈ H →
      (∀ l : ℕ, l.Prime → ∃ c : Fin l, ∀ h ∈ H, ¬ l ∣ c.val + h) →
      ∀ q r : ℕ, 1 ≤ r → r < q → r.Coprime q →
        (∀ h ∈ H, (r + h).Coprime q) →
        let S := fun p : ℕ => p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
          (∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H)
        let G := fun a b : ℕ => a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
        ∀ᶠ x : ℝ in atTop,
          ({b : ℕ | (b : ℝ) ≤ x ∧ ∃ a t u : ℕ, G a b ∧ G t u ∧ u = a ∧
            b < 2*u ∧ u-t < b-a ∧ b-a < 2*(u-t) ∧
            ∀ v w : ℕ, b ≤ 4*w → 2*w ≤ b → G v w → w-v < u-t}.ncard : ℝ)
              ≤ A * Real.log x

/-- Separated large gaps. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : ℝ, 0 < A ∧
    ∀ H : Finset ℕ, H.card = k → 0 ∈ H →
      (∀ l : ℕ, l.Prime → ∃ c : Fin l, ∀ h ∈ H, ¬ l ∣ c.val + h) →
      ∀ q r : ℕ, 1 ≤ r → r < q → r.Coprime q →
        (∀ h ∈ H, (r + h).Coprime q) →
        let S := fun p : ℕ => p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
          (∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H)
        let G := fun a b : ℕ => a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
        ∀ᶠ x : ℝ in atTop,
          ({b : ℕ | (b : ℝ) ≤ x ∧ ∃ a t u : ℕ, G a b ∧ G t u ∧ u < a ∧
            b < 2*u ∧ u-t < b-a ∧ b-a < 2*(u-t) ∧
            ∀ v w : ℕ, b ≤ 4*w → 2*w ≤ b → G v w → w-v < u-t}.ncard : ℝ)
              ≤ A * Real.log x

lemma closeOfLog {m n : ℕ} (hm : 0 < m) (h : Nat.log 2 m = Nat.log 2 n) :
    n < 2 * m := by
  have hl := Nat.pow_log_le_self 2 hm.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [← h, pow_succ] at hu
  omega

/-- A count for any ordered set of starts, with arbitrary exceptional
sets covering the two types of local coincidences. -/
lemma localPacking (S : ℕ → Prop) (x : ℝ) (D E : Set ℕ)
    (hd : D.Finite) (he : E.Finite) :
    let G := fun a b : ℕ => a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
    let R := {b : ℕ | (b : ℝ) ≤ x ∧ ∃ a, G a b ∧
      ∀ v w, w < b → G v w → w-v < b-a}
    (∀ a b t u : ℕ, (b : ℝ) ≤ x → G a b → G t u → u ≤ a →
      b < 2*u → u-t < b-a → b-a < 2*(u-t) →
      (∀ v w : ℕ, b ≤ 4*w → 2*w ≤ b → G v w → w-v < u-t) →
      b ∈ D ∨ b ∈ E) →
    R.ncard ≤ 2 * Nat.log 2 ⌊x⌋₊ + 1 + (D.ncard + E.ncard) := by
  classical
  intro G R covers
  have spec (b) (hb : b ∈ R) : ∃ a, G a b ∧ ∀ v w, w < b → G v w → w-v < b-a :=
    hb.2
  let p (b : ℕ) := if h : b ∈ R then (spec b h).choose else 0
  have hp (b) (hb : b ∈ R) : G (p b) b ∧ ∀ v w, w < b → G v w → w-v < b-p b := by
    simp only [p, dif_pos hb]
    exact (spec b hb).choose_spec
  let idx (b : ℕ) := Nat.log 2 b + Nat.log 2 (b-p b)
  let F := R \ (D ∪ E)
  have step (u b : ℕ) (hu : u ∈ F) (hb : b ∈ F) (hlt : u < b) : idx u < idx b := by
    obtain ⟨gu, ru⟩ := hp u hu.1
    obtain ⟨gb, rb⟩ := hp b hb.1
    have inc := rb (p u) u hlt gu
    have h₁ := Nat.log_mono_right (b := 2) hlt.le
    have h₂ := Nat.log_mono_right (b := 2) inc.le
    by_contra hn
    unfold idx at hn
    have ht := gu.1
    have ub : u ≤ p b := le_of_not_gt fun h => gb.2.2.2 u h hlt gu.2.2.1
    have short : b < 2*u := closeOfLog (by omega) (by omega)
    apply hb.2
    apply covers (p b) b (p u) u hb.1.1 gb gu ub short inc
      (closeOfLog (by omega) (by omega))
    intro v w _ hw gw
    exact ru v w (by omega) gw
  have inj : Set.InjOn idx F := by
    intro u hu b hb eq
    rcases lt_trichotomy u b with h | h | h
    · exact ((step u b hu hb h).ne eq).elim
    · exact h
    · exact ((step b u hb hu h).ne eq.symm).elim
  have maps (b) (hb : b ∈ F) : idx b ∈ Set.Iic (2 * Nat.log 2 ⌊x⌋₊) := by
    have h : b ≤ ⌊x⌋₊ := Nat.le_floor hb.1.1
    have h₁ := Nat.log_mono_right (b := 2) h
    have h₂ := Nat.log_mono_right (b := 2) (Nat.sub_le b (p b))
    change idx b ≤ _
    unfold idx
    omega
  have card := Set.ncard_le_ncard_of_injOn idx maps inj (Set.finite_Iic _)
  rw [Set.ncard_Iic_nat] at card
  have rf : R.Finite := (Set.finite_Iic ⌊x⌋₊).subset fun _ h => Nat.le_floor h.1
  have sf : F.Finite := rf.subset Set.diff_subset
  have sub : R ⊆ F ∪ (D ∪ E) := fun b hb =>
    (em (b ∈ D ∪ E)).elim Or.inr (fun hn => Or.inl ⟨hb, hn⟩)
  exact (Set.ncard_le_ncard sub (sf.union (hd.union he))).trans
    ((Set.ncard_union_le F (D ∪ E)).trans (Nat.add_le_add card (Set.ncard_union_le D E)))

lemma scalesBound {x : ℝ} (hx : 2 ≤ x) :
    (2 * (Nat.log 2 ⌊x⌋₊ : ℝ) + 1) ≤ (3 / Real.log 2) * Real.log x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have he : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x := by
    refine le_trans ?_ (Nat.floor_le (by linarith : 0 ≤ x))
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  have hb := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1901_03785.main := by
  intro h₁ h₂ k hk
  obtain ⟨A, hA, ha⟩ := h₁ k hk
  obtain ⟨B, hB, hb⟩ := h₂ k hk
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨k + 2 + A + B + 3 / Real.log 2, ?_, ?_⟩
  · have hp : 0 < 3 / Real.log 2 := by positivity
    linarith
  intro H hH h0 ho q r hr hrq hc hh
  let S := fun p : ℕ => p % q = r ∧ (∀ h ∈ H, (p + h).Prime) ∧
    (∀ d : ℕ, (∃ h ∈ H, d ≤ h) → (p + d).Prime → d ∈ H)
  let G := fun a b : ℕ => a < b ∧ S a ∧ S b ∧ ∀ c, a < c → c < b → ¬ S c
  filter_upwards [ha H hH h0 ho q r hr hrq hc hh, hb H hH h0 ho q r hr hrq hc hh,
    eventually_ge_atTop (2 : ℝ)] with x hD hE hx
  let R := {b : ℕ | (b : ℝ) ≤ x ∧ ∃ a, G a b ∧ ∀ v w, w < b → G v w → w-v < b-a}
  let P := fun (rel : ℕ → ℕ → Prop) =>
    {b : ℕ | (b : ℝ) ≤ x ∧ ∃ a t u : ℕ, G a b ∧ G t u ∧ rel u a ∧
      b < 2*u ∧ u-t < b-a ∧ b-a < 2*(u-t) ∧
      ∀ v w : ℕ, b ≤ 4*w → 2*w ≤ b → G v w → w-v < u-t}
  have fin (rel) : (P rel).Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset fun _ h => Nat.le_floor h.1
  let D := P Eq
  let E := P (· < ·)
  change (D.ncard : ℝ) ≤ A * Real.log x at hD
  change (E.ncard : ℝ) ≤ B * Real.log x at hE
  change (R.ncard : ℝ) < _
  have hn : R.ncard ≤ 2 * Nat.log 2 ⌊x⌋₊ + 1 + (D.ncard + E.ncard) := by
    apply localPacking S x D E (fin _) (fin _)
    intro a b t u hxb gab gtu hua hbu hg hu hw
    rcases hua.eq_or_lt with h | h
    · exact Or.inl ⟨hxb, a, t, u, gab, gtu, h, hbu, hg, hu, hw⟩
    · exact Or.inr ⟨hxb, a, t, u, gab, gtu, h, hbu, hg, hu, hw⟩
  have hreal : (R.ncard : ℝ) ≤ 2 * (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 +
      ((D.ncard : ℝ) + (E.ncard : ℝ)) := by exact_mod_cast hn
  have hpos : 0 < Real.log x := hl.trans_le (Real.log_le_log (by norm_num) hx)
  have hslack : 0 < ((k : ℝ) + 2) * Real.log x := by positivity
  linarith only [hreal, scalesBound hx, hD, hE, hslack]

end OMA.R_arxiv_1901_03785_R2
