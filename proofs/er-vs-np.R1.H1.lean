import OMAReductions.R_er_vs_np_R1
import Mathlib

open OMA.S_er_vs_np

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

private theorem bitsVal_bits (n : ℕ) : bitsVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero =>
    have hb0 : Nat.bits 0 = [] := rfl
    simp [hb0, bitsVal]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      have hb0 : Nat.bits 0 = [] := rfl
      simp [hb0, bitsVal]
    · have hb : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun h0 => h ⟨h0, rfl⟩
          simpa [Nat.bit_false] using Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
        · simp
      rw [hb, bitsVal, ih]
      cases b <;> simp [Nat.bit]
      omega

private theorem bits_inj {m n : ℕ} (h : Nat.bits m = Nat.bits n) : m = n := by
  have := congrArg bitsVal h
  simpa [bitsVal_bits] using this

private theorem flatMap_pair_append_inj :
    ∀ (xs ys : List Bool) (r₁ r₂ : List Bool),
      xs.flatMap (fun b => [true, b]) ++ false :: false :: r₁ =
        ys.flatMap (fun b => [true, b]) ++ false :: false :: r₂ →
      xs = ys ∧ r₁ = r₂
  | [], [], r₁, r₂, h => by simpa using h
  | [], y :: ys, r₁, r₂, h => by simp at h
  | x :: xs, [], r₁, r₂, h => by simp at h
  | x :: xs, y :: ys, r₁, r₂, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    rcases h with ⟨rfl, hrest⟩
    obtain ⟨hxs, hr⟩ := flatMap_pair_append_inj xs ys r₁ r₂ hrest
    exact ⟨congrArg (x :: ·) hxs, hr⟩

private theorem pair_inj (x₁ w₁ x₂ w₂ : List Bool)
    (h : pair x₁ w₁ = pair x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  simp only [pair, List.append_assoc, List.cons_append, List.nil_append] at h
  exact flatMap_pair_append_inj x₁ x₂ w₁ w₂ h

private theorem code_append_inj {m n : ℕ} {r₁ r₂ : List Bool}
    (h : code m ++ r₁ = code n ++ r₂) : m = n ∧ r₁ = r₂ := by
  simp only [code, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hb, hr⟩ := flatMap_pair_append_inj (Nat.bits m) (Nat.bits n) r₁ r₂ h
  exact ⟨bits_inj hb, hr⟩

private theorem codeInt_append_inj {z₁ z₂ : ℤ} {r₁ r₂ : List Bool}
    (h : codeInt z₁ ++ r₁ = codeInt z₂ ++ r₂) : z₁ = z₂ ∧ r₁ = r₂ := by
  simp only [codeInt, List.cons_append, List.cons.injEq] at h
  obtain ⟨hsign, hrest⟩ := h
  obtain ⟨hnat, hr⟩ := code_append_inj hrest
  refine ⟨?_, hr⟩
  by_cases h1 : z₁ < 0 <;> by_cases h2 : z₂ < 0 <;> simp [h1, h2] at hsign <;> omega

private theorem code_ne_of_ne {m n : ℕ} (hne : m ≠ n) (r₁ r₂ : List Bool) :
    code m ++ r₁ ≠ code n ++ r₂ := fun h => hne (code_append_inj h).1

private theorem term_encode_append_inj :
    ∀ (s t : Term) (r₁ r₂ : List Bool),
      s.encode ++ r₁ = t.encode ++ r₂ → s = t ∧ r₁ = r₂
  | .var i, .var j, r₁, r₂, h => by
    simp only [Term.encode, List.append_assoc] at h
    obtain ⟨_, h'⟩ := code_append_inj h
    obtain ⟨hij, hr⟩ := code_append_inj h'
    exact ⟨by rw [hij], hr⟩
  | .const z₁, .const z₂, r₁, r₂, h => by
    simp only [Term.encode, List.append_assoc] at h
    obtain ⟨_, h'⟩ := code_append_inj h
    obtain ⟨hz, hr⟩ := codeInt_append_inj h'
    exact ⟨by rw [hz], hr⟩
  | .add s₁ t₁, .add s₂ t₂, r₁, r₂, h => by
    simp only [Term.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨hs, h2⟩ := term_encode_append_inj s₁ s₂ (t₁.encode ++ r₁) (t₂.encode ++ r₂) h1
    obtain ⟨ht, hr⟩ := term_encode_append_inj t₁ t₂ r₁ r₂ h2
    exact ⟨by rw [hs, ht], hr⟩
  | .mul s₁ t₁, .mul s₂ t₂, r₁, r₂, h => by
    simp only [Term.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨hs, h2⟩ := term_encode_append_inj s₁ s₂ (t₁.encode ++ r₁) (t₂.encode ++ r₂) h1
    obtain ⟨ht, hr⟩ := term_encode_append_inj t₁ t₂ r₁ r₂ h2
    exact ⟨by rw [hs, ht], hr⟩
  | .neg t₁, .neg t₂, r₁, r₂, h => by
    simp only [Term.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨ht, hr⟩ := term_encode_append_inj t₁ t₂ r₁ r₂ h1
    exact ⟨by rw [ht], hr⟩
  | .var _, .const _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .var _, .add _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .var _, .mul _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .var _, .neg _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .const _, .var _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .const _, .add _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .const _, .mul _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .const _, .neg _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .add _ _, .var _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .add _ _, .const _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .add _ _, .mul _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .add _ _, .neg _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .mul _ _, .var _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .mul _ _, .const _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .mul _ _, .add _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .mul _ _, .neg _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .neg _, .var _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .neg _, .const _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .neg _, .add _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .neg _, .mul _ _, _, _, h => absurd (by simpa [Term.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)

private theorem formula_encode_append_inj :
    ∀ (φ ψ : Formula) (r₁ r₂ : List Bool),
      φ.encode ++ r₁ = ψ.encode ++ r₂ → φ = ψ ∧ r₁ = r₂
  | .eqZero s, .eqZero t, r₁, r₂, h => by
    simp only [Formula.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨hst, hr⟩ := term_encode_append_inj s t r₁ r₂ h1
    exact ⟨by rw [hst], hr⟩
  | .pos s, .pos t, r₁, r₂, h => by
    simp only [Formula.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨hst, hr⟩ := term_encode_append_inj s t r₁ r₂ h1
    exact ⟨by rw [hst], hr⟩
  | .not φ, .not ψ, r₁, r₂, h => by
    simp only [Formula.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨hfp, hr⟩ := formula_encode_append_inj φ ψ r₁ r₂ h1
    exact ⟨by rw [hfp], hr⟩
  | .and φ₁ ψ₁, .and φ₂ ψ₂, r₁, r₂, h => by
    simp only [Formula.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨hφ, h2⟩ := formula_encode_append_inj φ₁ φ₂ (ψ₁.encode ++ r₁) (ψ₂.encode ++ r₂) h1
    obtain ⟨hψ, hr⟩ := formula_encode_append_inj ψ₁ ψ₂ r₁ r₂ h2
    exact ⟨by rw [hφ, hψ], hr⟩
  | .or φ₁ ψ₁, .or φ₂ ψ₂, r₁, r₂, h => by
    simp only [Formula.encode, List.append_assoc] at h
    obtain ⟨_, h1⟩ := code_append_inj h
    obtain ⟨hφ, h2⟩ := formula_encode_append_inj φ₁ φ₂ (ψ₁.encode ++ r₁) (ψ₂.encode ++ r₂) h1
    obtain ⟨hψ, hr⟩ := formula_encode_append_inj ψ₁ ψ₂ r₁ r₂ h2
    exact ⟨by rw [hφ, hψ], hr⟩
  | .eqZero _, .pos _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .eqZero _, .not _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .eqZero _, .and _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .eqZero _, .or _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .pos _, .eqZero _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .pos _, .not _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .pos _, .and _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .pos _, .or _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .not _, .eqZero _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .not _, .pos _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .not _, .and _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .not _, .or _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .and _ _, .eqZero _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .and _ _, .pos _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .and _ _, .not _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .and _ _, .or _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .or _ _, .eqZero _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .or _ _, .pos _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .or _ _, .not _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)
  | .or _ _, .and _ _, _, _, h => absurd (by simpa [Formula.encode, List.append_assoc] using h) (code_ne_of_ne (by decide) _ _)

private theorem formula_encode_inj (φ₁ φ₂ : Formula) (h : φ₁.encode = φ₂.encode) : φ₁ = φ₂ :=
  (formula_encode_append_inj φ₁ φ₂ [] [] (by simpa using h)).1

theorem OMA.solution : OMA.R_er_vs_np_R1.H1 :=
  ⟨formula_encode_inj, pair_inj,
    ⟨.eqZero (.const 0), fun _ => 0, by simp [Formula.Holds, Term.eval]⟩,
    ⟨.eqZero (.const 1), fun _ h => by simp [Formula.Holds, Term.eval] at h⟩⟩
