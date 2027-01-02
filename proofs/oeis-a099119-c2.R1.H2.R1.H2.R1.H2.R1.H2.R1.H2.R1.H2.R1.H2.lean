-- Credit: @CainMinami
import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA_A099119_M40_R20

private def M0 : ℕ := 2 ^ 35 * 5 ^ 8
private def R0 : ℕ :=
  37 ^ 1 * (31 ^ 1 * (29 ^ 1 * (23 ^ 1 * (19 ^ 2 * (17 ^ 2 * (13 ^ 3 * (11 ^ 3 * (7 ^ 5 * 3 ^ 18))))))))
private def A0 : ℕ := 4 * 20 * M0

private def M1 : ℕ := 5488629279099587
private def M2 : ℕ := 3109795740397

private def m41 : ℕ := 2034763465627
private def m43 : ℕ := 6237396793129
private def m47 : ℕ := 72681811847663
private def m53 : ℕ := 7158611398743913
private def m59 : ℕ := 366393610322430301
private def m61 : ℕ := 1984384610073377053
private def m67 : ℕ := 104691029731098092329
private def m71 : ℕ := 1190617641433909087167
private def m73 : ℕ := 9252295175367993756079
private def m79 : ℕ := 347197721727353208346523
private def m83 : ℕ := 6291258897363309591367501
private def m89 : ℕ := 572888512738953365668202395
private def m97 : ℕ := 155266298653368986949224926639
private def m137 : ℕ := 159135033300589752913608114335149361456587
private def m401 : ℕ := 4800320033793032278725700974698168018185969490127398934661800888749759442893557361670725692390665218372792573362438842331

private def bitB (mask k : ℕ) : Bool := (mask >>> k) % 2 == 1

private lemma qr_of_sq_add1 (q mask n x : ℕ) (hq : 0 < q)
    (hm : ∀ y, y < q → bitB mask ((y * y + q - 1) % q) = true)
    (hx : x ^ 2 = n + 1) : bitB mask (n % q) = true := by
  have hy : x % q < q := Nat.mod_lt x hq
  have h1 : (x % q * (x % q)) % q = (n % q + 1) % q := by
    rw [← Nat.mul_mod, ← pow_two, hx, Nat.mod_add_mod]
  have hmod : (x % q * (x % q) + q - 1) % q = n % q := by
    have hadd : x % q * (x % q) + q - 1 = x % q * (x % q) + (q - 1) := by omega
    rw [hadd, Nat.add_mod, h1]
    have hu : n % q < q := Nat.mod_lt n hq
    by_cases hlt : n % q + 1 < q
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
      have hsum : n % q + 1 + (q - 1) = n % q + q := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · have heq : n % q + 1 = q := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
      omega
  simpa [hmod] using hm (x % q) hy

private lemma qrm41 : ∀ y, y < 41 → bitB m41 ((y * y + 41 - 1) % 41) = true := by decide +kernel
private lemma qrm43 : ∀ y, y < 43 → bitB m43 ((y * y + 43 - 1) % 43) = true := by decide +kernel
private lemma qrm47 : ∀ y, y < 47 → bitB m47 ((y * y + 47 - 1) % 47) = true := by decide +kernel
private lemma qrm53 : ∀ y, y < 53 → bitB m53 ((y * y + 53 - 1) % 53) = true := by decide +kernel
private lemma qrm59 : ∀ y, y < 59 → bitB m59 ((y * y + 59 - 1) % 59) = true := by decide +kernel
private lemma qrm61 : ∀ y, y < 61 → bitB m61 ((y * y + 61 - 1) % 61) = true := by decide +kernel
private lemma qrm67 : ∀ y, y < 67 → bitB m67 ((y * y + 67 - 1) % 67) = true := by decide +kernel
private lemma qrm71 : ∀ y, y < 71 → bitB m71 ((y * y + 71 - 1) % 71) = true := by decide +kernel
private lemma qrm73 : ∀ y, y < 73 → bitB m73 ((y * y + 73 - 1) % 73) = true := by decide +kernel
private lemma qrm79 : ∀ y, y < 79 → bitB m79 ((y * y + 79 - 1) % 79) = true := by decide +kernel
private lemma qrm83 : ∀ y, y < 83 → bitB m83 ((y * y + 83 - 1) % 83) = true := by decide +kernel
private lemma qrm89 : ∀ y, y < 89 → bitB m89 ((y * y + 89 - 1) % 89) = true := by decide +kernel
private lemma qrm97 : ∀ y, y < 97 → bitB m97 ((y * y + 97 - 1) % 97) = true := by decide +kernel
private lemma qrm137 : ∀ y, y < 137 → bitB m137 ((y * y + 137 - 1) % 137) = true := by decide +kernel
private lemma qrm401 : ∀ y, y < 401 → bitB m401 ((y * y + 401 - 1) % 401) = true := by decide +kernel

private def okMod1 (r1 : ℕ) : Bool :=
  !(bitB m41 (r1 % 41)) || !(bitB m43 (r1 % 43)) || !(bitB m47 (r1 % 47)) ||
  !(bitB m53 (r1 % 53)) || !(bitB m59 (r1 % 59)) || !(bitB m61 (r1 % 61)) ||
  !(bitB m67 (r1 % 67)) || !(bitB m71 (r1 % 71)) || !(bitB m73 (r1 % 73))

private def okMod2 (r2 : ℕ) : Bool :=
  !(bitB m79 (r2 % 79)) || !(bitB m83 (r2 % 83)) || !(bitB m89 (r2 % 89)) ||
  !(bitB m97 (r2 % 97)) || !(bitB m137 (r2 % 137)) || !(bitB m401 (r2 % 401))

private lemma qr_mod_dvd (M q mask n x : ℕ) (hq : 0 < q) (hdvd : q ∣ M)
    (hm : ∀ y, y < q → bitB mask ((y * y + q - 1) % q) = true)
    (hx : x ^ 2 = n + 1) : bitB mask (n % M % q) = true := by
  rw [Nat.mod_mod_of_dvd n hdvd]
  exact qr_of_sq_add1 q mask n x hq hm hx

private lemma okMod1_spec (n : ℕ) (h : okMod1 (n % M1) = true) (x : ℕ) : x ^ 2 ≠ n + 1 := by
  intro hx
  have h41 := qr_mod_dvd M1 41 m41 n x (by decide) (by decide) qrm41 hx
  have h43 := qr_mod_dvd M1 43 m43 n x (by decide) (by decide) qrm43 hx
  have h47 := qr_mod_dvd M1 47 m47 n x (by decide) (by decide) qrm47 hx
  have h53 := qr_mod_dvd M1 53 m53 n x (by decide) (by decide) qrm53 hx
  have h59 := qr_mod_dvd M1 59 m59 n x (by decide) (by decide) qrm59 hx
  have h61 := qr_mod_dvd M1 61 m61 n x (by decide) (by decide) qrm61 hx
  have h67 := qr_mod_dvd M1 67 m67 n x (by decide) (by decide) qrm67 hx
  have h71 := qr_mod_dvd M1 71 m71 n x (by decide) (by decide) qrm71 hx
  have h73 := qr_mod_dvd M1 73 m73 n x (by decide) (by decide) qrm73 hx
  unfold okMod1 at h
  rw [h41, h43, h47, h53, h59, h61, h67, h71, h73] at h
  simp at h

private lemma okMod2_spec (n : ℕ) (h : okMod2 (n % M2) = true) (x : ℕ) : x ^ 2 ≠ n + 1 := by
  intro hx
  have h79 := qr_mod_dvd M2 79 m79 n x (by decide) (by decide) qrm79 hx
  have h83 := qr_mod_dvd M2 83 m83 n x (by decide) (by decide) qrm83 hx
  have h89 := qr_mod_dvd M2 89 m89 n x (by decide) (by decide) qrm89 hx
  have h97 := qr_mod_dvd M2 97 m97 n x (by decide) (by decide) qrm97 hx
  have h137 := qr_mod_dvd M2 137 m137 n x (by decide) (by decide) qrm137 hx
  have h401 := qr_mod_dvd M2 401 m401 n x (by decide) (by decide) qrm401 hx
  unfold okMod2 at h
  rw [h79, h83, h89, h97, h137, h401] at h
  simp at h

private def check3 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, r1, r2, p3 => okMod1 r1 || okMod2 (r2 * p3 % M2)
  | j + 1, r1, r2, p3 =>
    (okMod1 r1 || okMod2 (r2 * p3 % M2)) &&
    check3 j (r1 * 3 % M1) r2 (p3 * 3)

private lemma check3_spec (j r1 r2 p3 : ℕ) (hr1 : r1 < M1) (h : check3 j r1 r2 p3 = true) :
    ∀ a ≤ j, ∀ n, n % M1 = r1 * 3 ^ a % M1 → n % M2 = r2 * (p3 * 3 ^ a) % M2 →
    ∀ x, x ^ 2 ≠ n + 1 := by
  induction j generalizing r1 p3 with
  | zero =>
    intro a ha n h1 h2 x
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    simp only [pow_zero, mul_one, Nat.mod_eq_of_lt hr1] at h1
    simp only [pow_zero, mul_one] at h2
    simp only [check3, Bool.or_eq_true] at h
    rcases h with h | h
    · exact okMod1_spec n (h1 ▸ h) x
    · exact okMod2_spec n (h2 ▸ h) x
  | succ k ih =>
    simp only [check3, Bool.and_eq_true, Bool.or_eq_true] at h
    intro a ha n h1 h2 x
    cases a with
    | zero =>
      simp only [pow_zero, mul_one, Nat.mod_eq_of_lt hr1] at h1
      simp only [pow_zero, mul_one] at h2
      rcases h.1 with h1' | h2'
      · exact okMod1_spec n (h1 ▸ h1') x
      · exact okMod2_spec n (h2 ▸ h2') x
    | succ b =>
      have h1' : n % M1 = (r1 * 3 % M1) * 3 ^ b % M1 := by
        rw [h1, pow_succ', ← mul_assoc, Nat.mod_mul_mod]
      have h2' : n % M2 = r2 * ((p3 * 3) * 3 ^ b) % M2 := by
        rw [h2]; congr 2; ring
      exact ih (r1 * 3 % M1) (p3 * 3) (Nat.mod_lt _ (by decide)) h.2
        b (Nat.le_of_succ_le_succ ha) n h1' h2' x

private lemma check3_leaf {r1 r2 : ℕ} (hr1 : r1 < M1) (_hr2 : r2 < M2)
    (h : check3 18 r1 r2 1 = true) :
    ∀ n, n % M1 = r1 → n % M2 = r2 → ∀ e, e ∣ 3 ^ 18 → ∀ x, x ^ 2 ≠ n * e + 1 := by
  intro n h1 h2 e he x
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp he
  exact check3_spec 18 r1 r2 1 hr1 h a ha (n * 3 ^ a)
    (by rw [← Nat.mod_mul_mod, h1])
    (by rw [one_mul, ← Nat.mod_mul_mod, h2]) x

private def checkPrime (p : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, r1, r2 => f r1 r2
  | j + 1, r1, r2 => f r1 r2 && checkPrime p f j (r1 * p % M1) (r2 * p % M2)

private lemma checkPrime_spec {p k : ℕ} {f : ℕ → ℕ → Bool} {D : ℕ → Prop}
    (hf : ∀ r1 r2, r1 < M1 → r2 < M2 → f r1 r2 = true →
      ∀ n, n % M1 = r1 → n % M2 = r2 → ∀ e, D e → ∀ x, x ^ 2 ≠ n * e + 1)
    {r1 r2 : ℕ} (hr1 : r1 < M1) (hr2 : r2 < M2) (hchk : checkPrime p f k r1 r2 = true) :
    ∀ n, n % M1 = r1 → n % M2 = r2 →
    ∀ a ≤ k, ∀ e, D e → ∀ x, x ^ 2 ≠ n * (p ^ a * e) + 1 := by
  induction k generalizing r1 r2 with
  | zero =>
    intro n h1 h2 a ha e he x
    obtain rfl : a = 0 := Nat.le_zero.mp ha
    simpa using hf r1 r2 hr1 hr2 hchk n h1 h2 e he x
  | succ j ih =>
    simp only [checkPrime, Bool.and_eq_true] at hchk
    intro n h1 h2 a ha e he x
    cases a with
    | zero =>
      simpa using hf r1 r2 hr1 hr2 hchk.1 n h1 h2 e he x
    | succ b =>
      have h1' : (n * p) % M1 = r1 * p % M1 := by rw [← Nat.mod_mul_mod, h1]
      have h2' : (n * p) % M2 = r2 * p % M2 := by rw [← Nat.mod_mul_mod, h2]
      have hres := ih (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hchk.2 (n * p) h1' h2'
        b (Nat.le_of_succ_le_succ ha) e he x
      convert hres using 2
      ring

private lemma checkPrime_dvd {p k B : ℕ} (hp : p.Prime) {f : ℕ → ℕ → Bool}
    (hf : ∀ r1 r2, r1 < M1 → r2 < M2 → f r1 r2 = true →
      ∀ n, n % M1 = r1 → n % M2 = r2 → ∀ e, e ∣ B → ∀ x, x ^ 2 ≠ n * e + 1)
    {r1 r2 : ℕ} (hr1 : r1 < M1) (hr2 : r2 < M2) (hchk : checkPrime p f k r1 r2 = true) :
    ∀ n, n % M1 = r1 → n % M2 = r2 → ∀ e, e ∣ p ^ k * B → ∀ x, x ^ 2 ≠ n * e + 1 := by
  intro n h1 h2 e he x
  obtain ⟨y, e', hy, he', rfl⟩ := Nat.dvd_mul.mp he
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  exact checkPrime_spec hf hr1 hr2 hchk n h1 h2 a ha e' he' x

private def checkAll (r1 r2 : ℕ) : Bool :=
  checkPrime 37 (checkPrime 31 (checkPrime 29 (checkPrime 23 (checkPrime 19
    (checkPrime 17 (checkPrime 13 (checkPrime 11 (checkPrime 7 (fun a b => check3 18 a b 1) 5) 3) 3) 2) 2) 1) 1) 1) 1 r1 r2

set_option maxHeartbeats 0 in
private lemma checkAll_ok : checkAll 3459114575580535 880142945031 = true := by
  decide +kernel

private lemma factor_c {c : ℕ} (hc : c ∣ (40 - 1).factorial)
    (hcop : Nat.Coprime 20 ((40 - 1).factorial / c)) :
    ∃ e, e ∣ R0 ∧ c = M0 * e := by
  obtain ⟨d, hd⟩ := hc
  have hF0 : (40 - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h => hF0 (by rw [hd, h, zero_mul]))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hF0 (by rw [hd, h, mul_zero]))
  rw [hd, Nat.mul_div_cancel_left d hc0] at hcop
  have hM0dvd : M0 ∣ 20 ^ 35 := by decide +kernel
  have hF : (40 - 1).factorial = M0 * R0 := by decide +kernel
  have hMd : Nat.Coprime M0 d := (hcop.pow_left 35).coprime_dvd_left hM0dvd
  have hdMR : d ∣ M0 * R0 := ⟨c, by rw [← hF, hd, mul_comm]⟩
  obtain ⟨e, he⟩ := hMd.symm.dvd_of_dvd_mul_left hdMR
  refine ⟨e, ⟨d, by rw [he, mul_comm]⟩, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hd0
  rw [← hd, hF, he]
  ring

end OMA_A099119_M40_R20

theorem OMA.solution : OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c x hc hcop hx
  obtain ⟨e, he, rfl⟩ := OMA_A099119_M40_R20.factor_c hc hcop
  have hspec :=
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 37) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 31) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 29) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 23) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 19) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 17) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 13) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 11) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.checkPrime_dvd (by norm_num : Nat.Prime 7) (fun _ _ h1 h2 h =>
    OMA_A099119_M40_R20.check3_leaf h1 h2 h) h1 h2 h) h1 h2 h) h1 h2 h) h1 h2 h) h1 h2 h) h1 h2 h) h1 h2 h) h1 h2 h)
    (by decide) (by decide) OMA_A099119_M40_R20.checkAll_ok
  have hneq := hspec OMA_A099119_M40_R20.A0 (by decide +kernel) (by decide +kernel) e he x
  apply hneq
  rw [hx]
  dsimp [OMA_A099119_M40_R20.A0]
  ring
