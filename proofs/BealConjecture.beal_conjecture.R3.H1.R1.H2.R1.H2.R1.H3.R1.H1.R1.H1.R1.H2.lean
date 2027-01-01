import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# H2 (75 < a ≤ 150) of BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1

Assume `a^4 + b^j = c^j`, so `a^4 = c^j - b^j = (c-b)·S` with `S = ∑_{k<j} c^k b^(j-1-k) ≥ c^(j-1)`.
* Case `j ∣ a` (`j·u·v = a`, `c-b = j^3·u^4`, `S = j·v^4`): `j·u·v = a ≤ 150` gives
  `u·v ≤ 30`, `v ≤ 30`, `j ≤ 150`, while `c ≥ 1 + 5^3 = 126`. Then
  `126^4 ≤ c^4 ≤ c^(j-1) ≤ S = j·v^4 ≤ 150·30^4 < 126^4`. Contradiction.
* Case `¬ j ∣ a` (`u·v = a`, `c-b = u^4`, `S = v^4`): `v^4 = S ≥ c^(j-1) ≥ c^4` gives `v ≥ c`,
  and `c = b + u^4 ≥ u^4 + 1`, so `u^5 < u·v = a ≤ 150`, hence `u ∈ {1, 2}`.
  Since `u = 1` gives `a = v` odd, the parity hypothesis and the mod 16 conditions give
  `b ≡ 0 or 15 (mod 16)` when `u = 1`, and `b` odd when `u = 2`; in both cases `c ≥ 16`.
  Then `16^(j-1) ≤ c^(j-1) ≤ a^4 ≤ 150^4` forces `j ≤ 8`, so `j ∈ {5, 7}`, and
  `u^4·c^(j-1) ≤ a^4 ≤ 150^4` gives `b ≤ 149`. For the finitely many rows
  (`u ∈ {1,2}`, `b ≤ 149`, `j ∈ {5,7}`, side condition) the kernel checks that
  `(b + u^4)^j - b^j` is not a fourth power `v^4` with `v ≤ 150`; but it equals `a^4`.
-/

namespace Aux

/-- `(c - b) * Σ k < j, c^k b^(j-1-k) = c^j - b^j` in `ℕ` when `b ≤ c`. -/
lemma S_mul (b c j : ℕ) (h : b ≤ c) :
    (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) = c ^ j - b ^ j :=
  geom_sum₂_mul_of_ge h j

/-- The sum is at least its last term `c^(j-1)`. -/
lemma S_ge (b c j : ℕ) (hj : 1 ≤ j) :
    c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (j - 1 - k))
    (fun k _ => Nat.zero_le _) hmem
  simpa using h

lemma le_of_pow_le (x y n : ℕ) (hn : 0 < n) (h : x ^ n ≤ y ^ n) : x ≤ y :=
  (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp h

/-- `hasFourth d n = true` iff some `1 ≤ v ≤ n` has `v^4 = d`. -/
def hasFourth (d : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => (n + 1) ^ 4 == d || hasFourth d n

lemma hasFourth_true {d : ℕ} : ∀ (n : ℕ) {v : ℕ}, 1 ≤ v → v ≤ n → v ^ 4 = d →
    hasFourth d n = true := by
  intro n
  induction n with
  | zero => intro v h1 h2; omega
  | succ n ih =>
    intro v h1 h2 hd
    show ((n + 1) ^ 4 == d || hasFourth d n) = true
    rw [Bool.or_eq_true_iff]
    rcases Nat.lt_or_ge v (n + 1) with hlt | hge
    · right
      exact ih h1 (by omega) hd
    · left
      have hveq : v = n + 1 := by omega
      rw [← hveq, hd]
      simp

/-- One candidate row `(u, b, j)` is acceptable: either it fails the side condition
(derived from the parity hypotheses), or `(b + u^4)^j - b^j` is not a fourth power
`v^4` with `v ≤ 150`. -/
def rowOK (u b j : ℕ) : Bool :=
  match u with
  | 1 => !(b % 16 == 0 || b % 16 == 15) || !hasFourth ((b + 1) ^ j - b ^ j) 150
  | 2 => !(b % 2 == 1) || !hasFourth ((b + 16) ^ j - b ^ j) 150
  | _ => true

lemma rows5 : ∀ i : Fin 2, ∀ b : Fin 149, rowOK (i.val + 1) (b.val + 1) 5 = true := by
  decide +kernel

lemma rows7 : ∀ i : Fin 2, ∀ b : Fin 149, rowOK (i.val + 1) (b.val + 1) 7 = true := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro a b c j u v h75 ha150 ha hb hbc _ _ _ hjp hjodd hj5 hu hv hvod hnjv _ hpar
    _ hevenB hevenC hcase habc
  have hbcl : b ≤ c := le_of_lt hbc
  have hA4 : a ^ 4 = c ^ j - b ^ j := by
    have := Nat.pow_le_pow_left hbcl j
    omega
  have hSge : c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) :=
    Aux.S_ge b c j (by omega)
  have hcpow4 : c ^ 4 ≤ c ^ (j - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rcases hcase with ⟨hnj, huv, hcb, hS⟩ | ⟨hjdiv, hjuv, hcb, hS⟩
  · -- Case A (¬ j ∣ a)
    have hc_eq : c = b + u ^ 4 := by omega
    have hSge4 : c ^ 4 ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) :=
      le_trans hcpow4 hSge
    have hvc : c ≤ v := by
      apply Aux.le_of_pow_le c v 4 (by norm_num)
      rw [← hS]
      exact hSge4
    have hu12 : u = 1 ∨ u = 2 := by
      by_contra hcon
      push_neg at hcon
      have hu3 : 3 ≤ u := by omega
      have hu81 : 81 ≤ u ^ 4 := by
        have := Nat.pow_le_pow_left hu3 4
        norm_num at this
        exact this
      have hcv : u ^ 4 + 1 ≤ v := by omega
      have hmul : u * (u ^ 4 + 1) ≤ u * v := Nat.mul_le_mul_left u hcv
      have hexp : u * (u ^ 4 + 1) = u * u ^ 4 + u := by ring
      have hm : 3 * 81 ≤ u * u ^ 4 := Nat.mul_le_mul hu3 hu81
      omega
    rcases hu12 with rfl | rfl
    · -- u = 1: a = v is odd, so b % 16 ∈ {0, 15}; c = b + 1
      have hc1 : c = b + 1 := by simpa using hc_eq
      have hav : a = v := by omega
      have hmod : b % 16 = 0 ∨ b % 16 = 15 := by
        have hodd : Odd a := hav ▸ hvod
        rcases hpar with ⟨haE, _⟩ | ⟨_, hbE, _⟩ | ⟨_, _, hcE⟩
        · rcases hodd with ⟨s, hs⟩
          rcases haE with ⟨t, ht⟩
          omega
        · left
          have := hevenB hbE
          omega
        · right
          exact hevenC hcE
      have hc16 : 16 ≤ c := by omega
      have h16 : 16 ^ (j - 1) ≤ 150 ^ 4 := by
        calc 16 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc16 _
          _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hSge
          _ = v ^ 4 := hS
          _ = a ^ 4 := by rw [hav]
          _ ≤ 150 ^ 4 := Nat.pow_le_pow_left ha150 4
      have hj8 : j ≤ 8 := by
        by_contra hcon
        have h9 : 8 ≤ j - 1 := by omega
        have h' : 16 ^ 8 ≤ 16 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h9
        norm_num at h' h16
        omega
      have hj57 : j = 5 ∨ j = 7 := by
        interval_cases j
        · exact Or.inl rfl
        · norm_num at hjp
        · exact Or.inr rfl
        · norm_num at hjp
      have hside : (b % 16 == 0 || b % 16 == 15) = true := by
        rcases hmod with h | h
        · rw [h]; simp
        · rw [h]; simp
      have hb1 : 1 ≤ b := by omega
      rcases hj57 with rfl | rfl
      · -- j = 5: c^4 ≤ 150^4 so b ≤ 149
        have hb149 : b ≤ 149 := by
          have h1 : c ^ 4 ≤ 150 ^ 4 := by
            calc c ^ 4 ≤ c ^ (5 - 1) := by norm_num
              _ ≤ ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) := hSge
              _ = v ^ 4 := hS
              _ = a ^ 4 := by rw [hav]
              _ ≤ 150 ^ 4 := Nat.pow_le_pow_left ha150 4
          have hc150 : c ≤ 150 := Aux.le_of_pow_le c 150 4 (by norm_num) h1
          omega
        have hr : Aux.rowOK (0 + 1) (b - 1 + 1) 5 = true :=
          Aux.rows5 ⟨0, by decide⟩ ⟨b - 1, by omega⟩
        rw [Nat.sub_add_cancel hb1] at hr
        simp only [Aux.rowOK] at hr
        rw [hside] at hr
        simp only [Bool.not_true, Bool.false_or] at hr
        have hft : Aux.hasFourth ((b + 1) ^ 5 - b ^ 5) 150 = true := by
          apply Aux.hasFourth_true 150 (v := a) (by omega) ha150
          rw [← hc1, hA4]
        rw [hft] at hr
        exact absurd hr (by decide)
      · -- j = 7: c^6 ≤ 150^4 so c ≤ 28, b ≤ 27
        have hb149 : b ≤ 149 := by
          have h1 : c ^ 6 ≤ 150 ^ 4 := by
            calc c ^ 6 ≤ c ^ (7 - 1) := by norm_num
              _ ≤ ∑ k ∈ Finset.range 7, c ^ k * b ^ (7 - 1 - k) := hSge
              _ = v ^ 4 := hS
              _ = a ^ 4 := by rw [hav]
              _ ≤ 150 ^ 4 := Nat.pow_le_pow_left ha150 4
          have hc28 : c ≤ 28 := by
            by_contra hcon
            push_neg at hcon
            have h' : 29 ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left hcon 6
            norm_num at h' h1
            omega
          omega
        have hr : Aux.rowOK (0 + 1) (b - 1 + 1) 7 = true :=
          Aux.rows7 ⟨0, by decide⟩ ⟨b - 1, by omega⟩
        rw [Nat.sub_add_cancel hb1] at hr
        simp only [Aux.rowOK] at hr
        rw [hside] at hr
        simp only [Bool.not_true, Bool.false_or] at hr
        have hft : Aux.hasFourth ((b + 1) ^ 7 - b ^ 7) 150 = true := by
          apply Aux.hasFourth_true 150 (v := a) (by omega) ha150
          rw [← hc1, hA4]
        rw [hft] at hr
        exact absurd hr (by decide)
    · -- u = 2: a = 2v is even, so b is odd; c = b + 16
      have hc16' : c = b + 16 := by simpa using hc_eq
      have haeven : Even a := by
        refine ⟨v, ?_⟩
        omega
      have hbod : b % 2 = 1 := by
        rcases hpar with ⟨_, hbO, _⟩ | ⟨haO, _⟩ | ⟨haO, _⟩
        · rcases hbO with ⟨s, hs⟩
          omega
        · rcases haeven with ⟨s, hs⟩
          rcases haO with ⟨t, ht⟩
          omega
        · rcases haeven with ⟨s, hs⟩
          rcases haO with ⟨t, ht⟩
          omega
      have hc16 : 16 ≤ c := by omega
      have h16 : 16 ^ (j - 1) ≤ 150 ^ 4 := by
        calc 16 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc16 _
          _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hSge
          _ = v ^ 4 := hS
          _ ≤ a ^ 4 := by
            rw [← huv]
            exact Nat.pow_le_pow_left (by omega : v ≤ 2 * v) 4
          _ ≤ 150 ^ 4 := Nat.pow_le_pow_left ha150 4
      have hj8 : j ≤ 8 := by
        by_contra hcon
        have h9 : 8 ≤ j - 1 := by omega
        have h' : 16 ^ 8 ≤ 16 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h9
        norm_num at h' h16
        omega
      have hj57 : j = 5 ∨ j = 7 := by
        interval_cases j
        · exact Or.inl rfl
        · norm_num at hjp
        · exact Or.inr rfl
        · norm_num at hjp
      have hside : (b % 2 == 1) = true := by rw [hbod]; simp
      have hb1 : 1 ≤ b := by omega
      rcases hj57 with rfl | rfl
      · -- j = 5: 16 c^4 ≤ 150^4 so c ≤ 75, b ≤ 59
        have hb149 : b ≤ 149 := by
          have h1 : 16 * c ^ 4 ≤ 150 ^ 4 := by
            calc 16 * c ^ 4 ≤ 16 * ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) :=
                  Nat.mul_le_mul_left 16 (by simpa using hSge)
              _ = 16 * v ^ 4 := by rw [hS]
              _ = a ^ 4 := by rw [← huv]; ring
              _ ≤ 150 ^ 4 := Nat.pow_le_pow_left ha150 4
          have hc75 : c ≤ 75 := by
            by_contra hcon
            push_neg at hcon
            have h' : 76 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hcon 4
            norm_num at h' h1
            omega
          omega
        have hr : Aux.rowOK (1 + 1) (b - 1 + 1) 5 = true :=
          Aux.rows5 ⟨1, by decide⟩ ⟨b - 1, by omega⟩
        rw [Nat.sub_add_cancel hb1] at hr
        simp only [Aux.rowOK] at hr
        rw [hside] at hr
        simp only [Bool.not_true, Bool.false_or] at hr
        have hft : Aux.hasFourth ((b + 16) ^ 5 - b ^ 5) 150 = true := by
          apply Aux.hasFourth_true 150 (v := a) (by omega) ha150
          rw [← hc16', hA4]
        rw [hft] at hr
        exact absurd hr (by decide)
      · -- j = 7: 16 c^6 ≤ 150^4 so c ≤ 17, b ≤ 1
        have hb149 : b ≤ 149 := by
          have h1 : 16 * c ^ 6 ≤ 150 ^ 4 := by
            calc 16 * c ^ 6 ≤ 16 * ∑ k ∈ Finset.range 7, c ^ k * b ^ (7 - 1 - k) :=
                  Nat.mul_le_mul_left 16 (by simpa using hSge)
              _ = 16 * v ^ 4 := by rw [hS]
              _ = a ^ 4 := by rw [← huv]; ring
              _ ≤ 150 ^ 4 := Nat.pow_le_pow_left ha150 4
          have hc17 : c ≤ 17 := by
            by_contra hcon
            push_neg at hcon
            have h' : 18 ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left hcon 6
            norm_num at h' h1
            omega
          omega
        have hr : Aux.rowOK (1 + 1) (b - 1 + 1) 7 = true :=
          Aux.rows7 ⟨1, by decide⟩ ⟨b - 1, by omega⟩
        rw [Nat.sub_add_cancel hb1] at hr
        simp only [Aux.rowOK] at hr
        rw [hside] at hr
        simp only [Bool.not_true, Bool.false_or] at hr
        have hft : Aux.hasFourth ((b + 16) ^ 7 - b ^ 7) 150 = true := by
          apply Aux.hasFourth_true 150 (v := a) (by omega) ha150
          rw [← hc16', hA4]
        rw [hft] at hr
        exact absurd hr (by decide)
  · -- Case B (j ∣ a)
    have hc126 : 126 ≤ c := by
      have h125 : 125 ≤ j ^ 3 * u ^ 4 := by
        have h1 : 125 ≤ j ^ 3 := by
          have := Nat.pow_le_pow_left hj5 3
          norm_num at this
          exact this
        have h2 : 1 ≤ u ^ 4 := Nat.one_le_pow 4 u hu
        calc (125 : ℕ) = 125 * 1 := (mul_one 125).symm
          _ ≤ j ^ 3 * u ^ 4 := Nat.mul_le_mul h1 h2
      omega
    have hjle : j ≤ 150 := by
      have h1 : j ≤ j * u := by
        simpa using Nat.mul_le_mul_left j hu
      have h2 : j * u ≤ j * u * v := by
        simpa using Nat.mul_le_mul_left (j * u) hv
      omega
    have huv30 : u * v ≤ 30 := by
      have h1 : j * (u * v) = a := by
        calc j * (u * v) = j * u * v := by ring
          _ = a := hjuv
      by_contra hcon
      push_neg at hcon
      have h2 : 5 * 31 ≤ j * (u * v) := Nat.mul_le_mul hj5 hcon
      omega
    have hv30 : v ≤ 30 := by
      have hu1 : 1 ≤ u := by omega
      have h1 : v ≤ u * v := by
        simpa using Nat.mul_le_mul_right v hu1
      omega
    have h1 : 126 ^ 4 ≤ j * v ^ 4 := by
      rw [← hS]
      exact le_trans (le_trans (Nat.pow_le_pow_left hc126 4) hcpow4) hSge
    have h2 : j * v ^ 4 ≤ 150 * 30 ^ 4 :=
      Nat.mul_le_mul hjle (Nat.pow_le_pow_left hv30 4)
    norm_num at h1 h2
    omega
