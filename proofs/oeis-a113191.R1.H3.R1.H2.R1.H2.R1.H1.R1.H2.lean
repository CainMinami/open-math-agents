import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-!
Idea: for 450 < u ≤ 600 and odd v < u with gcd(lucas u, lucas v) > 1 outside the excluded
residue case, one of the nine primes 2, 11, 29, 59, 139, 199, 521, 3571, 7069 divides
lucas u * lucas v to a power between 1 and 4; this is checked by a kernel computation over
all pairs (a recursive scan carrying the Lucas numbers).  Then lucas u * lucas v = a^p
with p ≥ 5 prime would give q | a, hence q^5 | q^p | a^p, a contradiction.
-/

open OMA.S_oeis_a113191 (lucas)

namespace Aux

def wits : List ℕ := [2, 11, 29, 59, 139, 199, 521, 3571, 7069]

def hasWit (Lu Lv : ℕ) : Bool :=
  let P := Lu * Lv
  wits.any (fun q => decide (q ∣ P) && !decide (q ^ 5 ∣ P))

def okPair (u Lu v Lv : ℕ) : Bool :=
  if v % 2 = 0 then true
  else if Nat.gcd Lu Lv = 1 then true
  else if v % 12 = 3 ∧ u % 3 ≠ 0 then true
  else hasWit Lu Lv

def scanV (u Lu : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m + 1, i, a, b => okPair u Lu i a && scanV u Lu m (i + 1) b (a + b)

def scanU : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | N + 1, a, b =>
      (if 450 < N + 1 ∧ N + 1 ≤ 600 then scanV (N + 1) a (N + 1) 0 2 1 else true)
        && scanU N (b - a) a

/-- Paired Lucas numbers: `(lucas n, lucas (n+1))`, structurally recursive in `n`. -/
def lucP : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => ((lucP n).2, (lucP n).1 + (lucP n).2)

lemma luc_step (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  simp [lucas]

lemma lucP_eq : ∀ n : ℕ, lucP n = (lucas n, lucas (n + 1))
  | 0 => rfl
  | n + 1 => by
      rw [lucP, lucP_eq n]
      simp only
      rw [← luc_step n]

lemma lucP_600 :
    lucP 600 = (
      246935852765152862276389138857893126556641451077000483026984783952895665381795073894321138832344188651015460198346838080800002,
      399550602814957037004275186348242278134796318932389257463514621664642086955226221761206580470841644135993302955292213795298001) := by
  decide +kernel

lemma check_true :
    scanU 600
      (246935852765152862276389138857893126556641451077000483026984783952895665381795073894321138832344188651015460198346838080800002)
      (399550602814957037004275186348242278134796318932389257463514621664642086955226221761206580470841644135993302955292213795298001) = true := by
  decide +kernel

lemma wits_prime : ∀ q ∈ wits, q.Prime := by
  intro q hq
  simp only [wits, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma hasWit_spec (Lu Lv : ℕ) (h : hasWit Lu Lv = true) :
    ∃ q ∈ wits, q.Prime ∧ q ∣ Lu * Lv ∧ ¬ q ^ 5 ∣ Lu * Lv := by
  simp only [hasWit] at h
  rw [List.any_eq_true] at h
  obtain ⟨q, hq, hq'⟩ := h
  rw [Bool.and_eq_true] at hq'
  obtain ⟨h1, h2⟩ := hq'
  rw [decide_eq_true_eq] at h1
  have h2' : decide (q ^ 5 ∣ Lu * Lv) = false := by
    cases hh : decide (q ^ 5 ∣ Lu * Lv) <;> simp_all
  have h3 : ¬ (q ^ 5 ∣ Lu * Lv) := decide_eq_false_iff_not.mp h2'
  exact ⟨q, hq, wits_prime q hq, h1, h3⟩

lemma scanV_spec : ∀ (m : ℕ) (u Lu i a b : ℕ), a = lucas i → b = lucas (i + 1) →
    scanV u Lu m i a b = true →
      ∀ j, i ≤ j → j < i + m → okPair u Lu j (lucas j) = true
  | 0, u, Lu, i, a, b, _, _, _, j, h1, h2 => by omega
  | m + 1, u, Lu, i, a, b, ha, hb, h, j, h1, h2 => by
      simp only [scanV] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hleft, hright⟩ := h
      rcases eq_or_lt_of_le h1 with hji | hlt
      · rw [← hji]
        rw [← ha]
        exact hleft
      · have hb' : b = lucas (i + 1) := hb
        have hab : a + b = lucas (i + 1 + 1) := by
          rw [ha, hb, ← luc_step]
        refine scanV_spec m u Lu (i + 1) b (a + b) hb' hab hright j (by omega) (by omega)

lemma scanU_spec : ∀ (N a b : ℕ), a = lucas N → b = lucas (N + 1) →
    scanU N a b = true → ∀ u, 450 < u → u ≤ N → u ≤ 600 →
      scanV u (lucas u) u 0 2 1 = true
  | 0, a, b, _, _, _, u, h1, h2, _ => by omega
  | N + 1, a, b, ha, hb, h, u, hu1, hu2, hu3 => by
      simp only [scanU] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hleft, hright⟩ := h
      rcases eq_or_lt_of_le hu2 with hNu | hlt
      · subst hNu
        have hcond : 450 < N + 1 ∧ N + 1 ≤ 600 := ⟨hu1, hu3⟩
        rw [if_pos hcond] at hleft
        rw [← ha]
        exact hleft
      · have ha' : b - a = lucas N := by
          rw [ha, hb]
          have hs : lucas (N + 1 + 1) = lucas N + lucas (N + 1) := luc_step N
          omega
        exact scanU_spec N (b - a) a ha' ha hright u hu1 (by omega) hu3

/-- The finite verification extracted from `check_true`. -/
theorem finite (u v : ℕ) (h450 : 450 < u) (hu600 : u ≤ 600) (hv : v < u)
    (hodd : Odd v) (hnc : ¬ Nat.Coprime (lucas u) (lucas v))
    (hnex : ¬ (v % 12 = 3 ∧ ¬ 3 ∣ u)) :
    ∃ q ∈ wits, q.Prime ∧ q ∣ lucas u * lucas v ∧ ¬ q ^ 5 ∣ lucas u * lucas v := by
  have hpair := lucP_600
  have h600 : lucas 600 =
      246935852765152862276389138857893126556641451077000483026984783952895665381795073894321138832344188651015460198346838080800002 := by
    have := congrArg Prod.fst (lucP_eq 600 ▸ hpair)
    simpa using this
  have h601 : lucas 601 =
      399550602814957037004275186348242278134796318932389257463514621664642086955226221761206580470841644135993302955292213795298001 := by
    have := congrArg Prod.snd (lucP_eq 600 ▸ hpair)
    simpa using this
  have hcheck : scanU 600 (lucas 600) (lucas 601) = true := by
    rw [h600, h601]
    exact check_true
  have hsU := scanU_spec 600 (lucas 600) (lucas 601) rfl rfl hcheck u h450 hu600 hu600
  have hsV := scanV_spec u u (lucas u) 0 2 1 rfl rfl hsU v (Nat.zero_le v) (by omega)
  have hvodd : v % 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hg : Nat.gcd (lucas u) (lucas v) ≠ 1 := by
    intro hg1
    exact hnc hg1
  have hex : ¬ (v % 12 = 3 ∧ u % 3 ≠ 0) := by
    rintro ⟨h1, h2⟩
    exact hnex ⟨h1, fun hd => h2 (Nat.dvd_iff_mod_eq_zero.mp hd)⟩
  simp only [okPair] at hsV
  rw [if_neg hvodd, if_neg hg, if_neg hex] at hsV
  exact hasWit_spec _ _ hsV

end Aux

theorem OMA.solution :
    OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u v a p h450 hu600 hv hodd hnc hp hp5 hns hnex heq
  obtain ⟨q, hqw, hqp, hqd, hq5⟩ := Aux.finite u v h450 hu600 hv hodd hnc hnex
  rw [heq] at hqd
  have hqa : q ∣ a := hqp.dvd_of_dvd_pow hqd
  have h1 : q ^ 5 ∣ q ^ p := Nat.pow_dvd_pow q hp5
  have h2 : q ^ p ∣ a ^ p := pow_dvd_pow_of_dvd hqa p
  exact hq5 (heq ▸ (dvd_trans h1 h2))
