import OMAReductions.R_oeis_a282290_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! For each n = 1001 + 4 i (i < 250) a table gives an admissible u in {4, 8, 16, 27}
(a power 2^(k+2), or 27 = 3^(2*0+3)) with u + 2 <= n and such that n - u has no prime
square divisor. Since 2 <= n - u <= 1997, every prime whose square divides n - u is at
most 43; the table check (split in five blocks of 50 rows, to keep the kernel's
reduction shallow) verifies that none of the primes up to 43 has square dividing n - u.
That u refutes the covering statement for n. -/

namespace OeisA282290H1S1

abbrev Adm (u : ℕ) : Prop :=
  (∃ k : ℕ, u = 2 ^ (k + 2)) ∨ ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3)

def primes44 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def admList : List ℕ := [4, 8, 16, 27]

def sqfreeB (m : ℕ) : Bool :=
  primes44.all (fun p => Nat.blt 0 (m % (p * p)))

lemma sqfreeB_spec (m p : ℕ) (hm : sqfreeB m = true) (hp : p ∈ primes44) :
    m % (p * p) ≠ 0 := by
  have h := Nat.blt_eq.mp (List.all_eq_true.mp hm p hp)
  omega

lemma prime_le44 (p : ℕ) (hp : p ≤ 44) (hpp : p.Prime) : p ∈ primes44 := by
  interval_cases p <;> first | (exfalso; revert hpp; decide) | simp [primes44]

lemma no_sq (m r : ℕ) (hm2 : 2 ≤ m) (hmle : m ≤ 1997)
    (hsq : sqfreeB m = true) (hrp : r.Prime) (hdvd : r ^ 2 ∣ m) : False := by
  have hdvd' : r * r ∣ m := by rwa [pow_two] at hdvd
  have hle : r * r ≤ m := Nat.le_of_dvd (by omega) hdvd'
  have hr44 : r ≤ 44 := by
    by_contra h
    have h45 : 45 ≤ r := by omega
    have h2 : 45 * 45 ≤ r * r := Nat.mul_le_mul h45 h45
    omega
  exact sqfreeB_spec m r hsq (prime_le44 r hr44 hrp) (Nat.mod_eq_zero_of_dvd hdvd')

lemma adm_of_mem_admList (u : ℕ) (hu : u ∈ admList) : Adm u := by
  simp only [admList, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0, by norm_num⟩
  · exact Or.inl ⟨1, by norm_num⟩
  · exact Or.inl ⟨2, by norm_num⟩
  · exact Or.inr ⟨3, 0, by decide, by decide, by norm_num⟩

def Good (i u : ℕ) : Prop :=
  u + 2 ≤ 1001 + 4 * i ∧ Adm u ∧
    ¬ ∃ r : ℕ, r.Prime ∧ r ≤ (1001 + 4 * i - u).sqrt ∧ r ^ 2 ∣ 1001 + 4 * i - u

def chkB (i u : ℕ) : Bool :=
  Nat.blt (u + 1) (1001 + 4 * i) && admList.contains u && sqfreeB (1001 + 4 * i - u)

lemma good_of_chkB (i u : ℕ) (hi : i < 250) (h : chkB i u = true) : Good i u := by
  unfold chkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hb, hc⟩, hs⟩ := h
  have h1 : u + 2 ≤ 1001 + 4 * i := by
    have := Nat.blt_eq.mp hb
    omega
  have hmem : u ∈ admList := List.contains_iff_mem.mp hc
  refine ⟨h1, adm_of_mem_admList u hmem, ?_⟩
  intro hcontra
  obtain ⟨r, hrp, _, hdvd⟩ := hcontra
  exact no_sq (1001 + 4 * i - u) r (by omega) (by omega) hs hrp hdvd

def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | i, u :: rest => chkB i u && chk (i + 1) rest

lemma chk_aux : ∀ (l : List ℕ) (i : ℕ), chk i l = true → i + l.length ≤ 250 →
    ∀ (j : ℕ), j < l.length → Good (i + j) (l.getD j 0) := by
  intro l
  induction l with
  | nil => intro i _ _ j hj; simp at hj
  | cons u tl ih =>
    intro i h hle j hj
    simp only [chk, Bool.and_eq_true] at h
    simp only [List.length_cons] at hle
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      exact good_of_chkB i u (by omega) h.1
    | succ j =>
      simp only [List.getD_cons_succ]
      have hj' : j < tl.length := by simpa using hj
      have hle' : (i + 1) + tl.length ≤ 250 := by omega
      have hrec := ih (i + 1) h.2 hle' j hj'
      have e : i + (j + 1) = (i + 1) + j := by omega
      rw [e]
      exact hrec

def rows0 : List ℕ := [4, 4, 4, 4, 4, 8, 4, 8, 27, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4]

lemma rows0_len : rows0.length = 50 := rfl

lemma rows0_ok : chk 0 rows0 = true := rfl

def rows1 : List ℕ := [8, 4, 4, 4, 4, 4, 4, 8, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 8, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 8, 4, 8, 4, 4, 4, 4]

lemma rows1_len : rows1.length = 50 := rfl

lemma rows1_ok : chk 50 rows1 = true := rfl

def rows2 : List ℕ := [4, 4, 4, 4, 8, 4, 8, 27, 4, 4, 4, 4, 8, 16, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 16, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 8, 4, 4, 4, 4, 8]

lemma rows2_len : rows2.length = 50 := rfl

lemma rows2_ok : chk 100 rows2 = true := rfl

def rows3 : List ℕ := [4, 4, 4, 4, 4, 8, 4, 8, 27, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 8, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 8, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4]

lemma rows3_len : rows3.length = 50 := rfl

lemma rows3_ok : chk 150 rows3 = true := rfl

def rows4 : List ℕ := [4, 4, 8, 16, 16, 4, 4, 8, 4, 4, 4, 4, 8, 16, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4, 8, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 8, 4]

lemma rows4_len : rows4.length = 50 := rfl

lemma rows4_ok : chk 200 rows4 = true := rfl


lemma close_a282290 (n i u : ℕ) (hEq : 1001 + 4 * i = n)
    (hu2 : u + 2 ≤ 1001 + 4 * i) (hAdm : Adm u)
    (hnot : ¬ ∃ r : ℕ, r.Prime ∧ r ≤ (1001 + 4 * i - u).sqrt ∧ r ^ 2 ∣ 1001 + 4 * i - u)
    (hcover : ∀ u : ℕ, u + 2 ≤ n → Adm u →
      ∃ r : ℕ, r.Prime ∧ r ≤ (n - u).sqrt ∧ r ^ 2 ∣ n - u) : False := by
  rw [hEq] at hu2 hnot
  obtain ⟨r, hrp, hrle, hdvd⟩ := hcover u hu2 hAdm
  exact hnot ⟨r, hrp, hrle, hdvd⟩

end OeisA282290H1S1

theorem OMA.solution : OMA.R_oeis_a282290_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hcover
  have hi250 : (n - 1001) / 4 < 250 := by omega
  have hEq : 1001 + 4 * ((n - 1001) / 4) = n := by omega
  by_cases h0 : (n - 1001) / 4 < 50
  · have hg := OeisA282290H1S1.chk_aux OeisA282290H1S1.rows0 0 OeisA282290H1S1.rows0_ok
      (by have hlen := OeisA282290H1S1.rows0_len; omega) ((n - 1001) / 4) h0
    simp only [Nat.zero_add] at hg
    obtain ⟨hu2, hAdm, hnot⟩ := hg
    exact OeisA282290H1S1.close_a282290 n ((n - 1001) / 4) _ hEq hu2 hAdm hnot hcover
  · by_cases h1 : (n - 1001) / 4 < 100
    · have hg := OeisA282290H1S1.chk_aux OeisA282290H1S1.rows1 50 OeisA282290H1S1.rows1_ok
        (by have hlen := OeisA282290H1S1.rows1_len; omega) ((n - 1001) / 4 - 50) (by have hlen := OeisA282290H1S1.rows1_len; omega)
      have e : 50 + ((n - 1001) / 4 - 50) = (n - 1001) / 4 := by omega
      rw [e] at hg
      obtain ⟨hu2, hAdm, hnot⟩ := hg
      exact OeisA282290H1S1.close_a282290 n ((n - 1001) / 4) _ hEq hu2 hAdm hnot hcover
    · by_cases h2 : (n - 1001) / 4 < 150
      · have hg := OeisA282290H1S1.chk_aux OeisA282290H1S1.rows2 100 OeisA282290H1S1.rows2_ok
          (by have hlen := OeisA282290H1S1.rows2_len; omega) ((n - 1001) / 4 - 100) (by have hlen := OeisA282290H1S1.rows2_len; omega)
        have e : 100 + ((n - 1001) / 4 - 100) = (n - 1001) / 4 := by omega
        rw [e] at hg
        obtain ⟨hu2, hAdm, hnot⟩ := hg
        exact OeisA282290H1S1.close_a282290 n ((n - 1001) / 4) _ hEq hu2 hAdm hnot hcover
      · by_cases h3 : (n - 1001) / 4 < 200
        · have hg := OeisA282290H1S1.chk_aux OeisA282290H1S1.rows3 150 OeisA282290H1S1.rows3_ok
            (by have hlen := OeisA282290H1S1.rows3_len; omega) ((n - 1001) / 4 - 150) (by have hlen := OeisA282290H1S1.rows3_len; omega)
          have e : 150 + ((n - 1001) / 4 - 150) = (n - 1001) / 4 := by omega
          rw [e] at hg
          obtain ⟨hu2, hAdm, hnot⟩ := hg
          exact OeisA282290H1S1.close_a282290 n ((n - 1001) / 4) _ hEq hu2 hAdm hnot hcover
        · have hg := OeisA282290H1S1.chk_aux OeisA282290H1S1.rows4 200 OeisA282290H1S1.rows4_ok
            (by have hlen := OeisA282290H1S1.rows4_len; omega) ((n - 1001) / 4 - 200) (by have hlen := OeisA282290H1S1.rows4_len; omega)
          have e : 200 + ((n - 1001) / 4 - 200) = (n - 1001) / 4 := by omega
          rw [e] at hg
          obtain ⟨hu2, hAdm, hnot⟩ := hg
          exact OeisA282290H1S1.close_a282290 n ((n - 1001) / 4) _ hEq hu2 hAdm hnot hcover
