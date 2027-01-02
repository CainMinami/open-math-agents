import OMAReductions.R_oeis_a230668_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_oeis_a230668_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a230668

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | _ + 1, 0 => 1 % m
  | f + 1, e =>
    let h := powModAux a m f (e / 2)
    if e % 2 = 0 then (h * h) % m else (a * ((h * h) % m)) % m

private lemma powModAux_eq (a m : ℕ) : ∀ f e : ℕ, e < 2 ^ f → powModAux a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [powModAux]
  | succ f ih =>
    intro e he
    cases e with
    | zero => simp [powModAux]
    | succ e =>
      have hdiv : (e + 1) / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      simp only [powModAux]
      rw [ih ((e + 1) / 2) hdiv]
      split_ifs with hpar
      · have h2 : (e + 1) / 2 + (e + 1) / 2 = e + 1 := by omega
        calc
          (a ^ ((e + 1) / 2) % m * (a ^ ((e + 1) / 2) % m)) % m
              = (a ^ ((e + 1) / 2) * a ^ ((e + 1) / 2)) % m := by rw [← Nat.mul_mod]
          _ = a ^ ((e + 1) / 2 + (e + 1) / 2) % m := by rw [← pow_add]
          _ = a ^ (e + 1) % m := by rw [h2]
      · have h2 : (e + 1) / 2 + (e + 1) / 2 = e := by omega
        calc
          (a * ((a ^ ((e + 1) / 2) % m * (a ^ ((e + 1) / 2) % m)) % m)) % m
              = (a * ((a ^ ((e + 1) / 2) * a ^ ((e + 1) / 2)) % m)) % m := by rw [← Nat.mul_mod]
          _ = (a * (a ^ ((e + 1) / 2) * a ^ ((e + 1) / 2))) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (a * a ^ ((e + 1) / 2 + (e + 1) / 2)) % m := by rw [← pow_add]
          _ = (a * a ^ e) % m := by rw [h2]
          _ = a ^ (e + 1) % m := by rw [← pow_succ']

private lemma check_powMod :
    ∀ k : Fin 16, powModAux 2 (325 + 20 * k.1) 12 (325 + 20 * k.1 - 1) ≠ 1 := by
  decide

private lemma not_good_step (k : ℕ) (hk : k < 16) : ¬ Good (325 + 20 * k) := by
  rintro (hp | ⟨_, hmod⟩)
  · have hdvd : 5 ∣ 325 + 20 * k := ⟨65 + 4 * k, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega
  · have hne := check_powMod ⟨k, hk⟩
    rw [powModAux_eq 2 (325 + 20 * k) 12 (325 + 20 * k - 1) (by omega)] at hne
    exact hne hmod

end OMA.R_oeis_a230668_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hrem hgood _
  have hk : (m - 317) / 20 < 16 := by omega
  have heq : 325 + 20 * ((m - 317) / 20) = m + 8 := by omega
  have hng := OMA.R_oeis_a230668_R1_H1_R1_H2_R1_H2_R1_H1.not_good_step ((m - 317) / 20) hk
  rw [heq] at hng
  exact hng hgood
