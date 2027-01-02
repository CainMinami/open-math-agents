import OMAReductions.R_oeis_a094709_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
For every `n` in the band I give a prime `p` such that `q = 2 · primorial n - p` is prime too; the
witness is `k = primorial n - p`. Since `p` is free, it is chosen so that `p - 1` is divisible by a
prime power `F` with `p < F ^ 3`, and likewise for `q` (powers of `2` and `3` by the Chinese
remainder theorem for all but the smallest `n`). An element of order `F` modulo every prime factor
forces all of these factors to be `1` modulo `F`, and one comparison modulo a small number `s`
rules out a product of two such factors. Each certificate costs one modular exponentiation.
-/

namespace PairCert

/-- Evaluate a natural number before substituting it. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- `y ^ W ^ m` modulo `N`. -/
def it (N W y m : ℕ) : ℕ := Nat.rec y (fun _ z => Nat.mod (Nat.pow z W) N) m

theorem it_modEq (N W y m : ℕ) : it N W y m ≡ y ^ W ^ m [MOD N] := by
  induction m with
  | zero =>
    rw [pow_zero, pow_one]
    exact Nat.ModEq.refl y
  | succ m ih =>
    have e : it N W y (m + 1) = (it N W y m) ^ W % N := rfl
    rw [e, pow_succ, pow_mul]
    exact (Nat.mod_modEq _ _).trans (ih.pow W)

/-- `a ^ e` modulo `N` for `e < 16 ^ k`, four bits at a time. -/
def pm (N a k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun _ f e =>
    Nat.mod (Nat.mul (Nat.pow (f (Nat.div e 16)) 16) (Nat.pow a (Nat.mod e 16))) N) k

theorem pm_modEq (N a k : ℕ) : ∀ e, e < 16 ^ k → pm N a k e ≡ a ^ e [MOD N] := by
  induction k with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    exact Nat.ModEq.refl 1
  | succ k ih =>
    intro e he
    have e1 : pm N a (k + 1) e = ((pm N a k (e / 16)) ^ 16 * a ^ (e % 16)) % N := rfl
    have h1 : e / 16 < 16 ^ k := by
      rw [pow_succ] at he
      omega
    have e2 : a ^ e = (a ^ (e / 16)) ^ 16 * a ^ (e % 16) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [e1, e2]
    exact (Nat.mod_modEq _ _).trans (((ih _ h1).pow 16).mul_right _)

theorem dvd_pred {N l e R a z r : ℕ} (hl : l.Prime) (hz : z ≡ a ^ (R * l ^ e) [MOD N])
    (h1 : z ^ l ≡ 1 [MOD N]) (hg : Nat.gcd (z - 1) N = 1) (z0 : 0 < z)
    (hr : r.Prime) (hrN : r ∣ N) : l ^ (e + 1) ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact l.Prime := ⟨hl⟩
  have cz : (z : ZMod r) = ((a : ZMod r) ^ R) ^ l ^ e := by
    rw [← pow_mul]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hz.of_dvd hrN)
  have c1 : (z : ZMod r) ^ l = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h1.of_dvd hrN)
  have ne1 : (z : ZMod r) ≠ 1 := by
    intro h
    have h' : ((z - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub z0, h]
      simp
    have d : r ∣ Nat.gcd (z - 1) N := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp h') hrN
    rw [hg] at d
    exact hr.one_lt.ne' (Nat.dvd_one.mp d)
  have ord : orderOf ((a : ZMod r) ^ R) = l ^ (e + 1) := by
    apply orderOf_eq_prime_pow
    · rw [← cz]
      exact ne1
    · rw [pow_succ, pow_mul, ← cz, c1]
  have a0 : (a : ZMod r) ^ R ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at ord
    exact (pow_pos hl.pos _).ne ord
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one a0

theorem prime_of {N F R : ℕ} (hN : N = F * R + 1) (hF : 1 < F) (hR : 0 < R) (h3 : N < F ^ 3)
    (hd : ∀ r : ℕ, r.Prime → r ∣ N → F ∣ r - 1)
    (hs : ∀ t : ℕ, t * t + 4 * (R / F) ≠ (R % F) * (R % F)) : N.Prime := by
  by_contra hp
  have FR : 0 < F * R := Nat.mul_pos (by omega) hR
  have hr : (N.minFac).Prime := Nat.minFac_prime (by omega)
  obtain ⟨s, hs'⟩ := N.minFac_dvd
  obtain ⟨u, hu⟩ := hd _ hr N.minFac_dvd
  have r1 : N.minFac = F * u + 1 := by
    have := hr.one_lt
    omega
  have rN : N.minFac ≠ N := fun h => hp (h ▸ hr)
  rw [r1] at hs' rN
  have s1 : 1 < s := by
    rcases Nat.lt_or_ge 1 s with h | h
    · exact h
    · interval_cases s
      · omega
      · exact absurd (by rw [hs']; ring) rN
  have u0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at r1
      have := hr.one_lt
      omega
    · exact h
  have hsF : F ∣ s - 1 := by
    have e : F * R = F * (u * s) + (s - 1) := by
      have : F * R + 1 = F * (u * s) + s := by rw [← hN, hs']; ring
      omega
    exact (Nat.dvd_add_right (Dvd.intro _ rfl)).mp (e ▸ Dvd.intro _ rfl)
  obtain ⟨v, hv⟩ := hsF
  have sv : s = F * v + 1 := by omega
  have v0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h] at sv
      omega
    · exact h
  have RE : R = F * (u * v) + (u + v) := by
    have : F * R = F * (F * (u * v) + (u + v)) := by
      have h : F * R + 1 = (F * u + 1) * (F * v + 1) := by rw [← hN, hs', sv]
      have h' : (F * u + 1) * (F * v + 1) = F * (F * (u * v) + (u + v)) + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have uvF : u * v < F := by
    have : (u * v) * (F * F) < F * (F * F) := by
      have h : F ^ 3 = F * (F * F) := by ring
      have h' : N = (u * v) * (F * F) + F * (u + v) + 1 := by rw [hN, RE]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have le : u + v ≤ u * v + 1 := by
    obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_lt u0
    obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_lt v0
    have : (0 + u' + 1) * (0 + v' + 1) = u' * v' + u' + v' + 1 := by ring
    omega
  have lt : u + v < F := by
    by_contra h
    have a1 : u + v = F := by omega
    have a2 : u * v = F - 1 := by omega
    obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
    have : N = (G + 1) ^ 3 + 1 := by
      rw [hN, RE, a1, a2, Nat.add_sub_cancel]
      ring
    omega
  have dm : R / F = u * v ∧ R % F = u + v := by
    rw [Nat.div_mod_unique (by omega)]
    exact ⟨by rw [RE]; ring, lt⟩
  rw [dm.1, dm.2] at hs
  rcases Nat.le_total u v with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hs t (by ring)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hs t (by ring)

/-- No `t < i` has `t ^ 2 + d ≡ c` modulo `s`. -/
def nosq (s c d i : ℕ) : Bool :=
  Nat.rec true (fun t b => Bool.and (Bool.not (Nat.beq (Nat.mod (Nat.add (Nat.mul t t) d) s) c)) b) i

theorem nosq_spec {s c d i : ℕ} (h : nosq s c d i = true) : ∀ t < i, (t * t + d) % s ≠ c := by
  induction i with
  | zero => intro t ht; omega
  | succ i ih =>
    have e : nosq s c d (i + 1) = (!(Nat.beq ((i * i + d) % s) c) && nosq s c d i) := rfl
    rw [e, Bool.and_eq_true] at h
    intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with h' | h'
    · subst h'
      intro hc
      have := h.1
      rw [hc, Nat.beq_refl] at this
      exact Bool.noConfusion this
    · exact ih h.2 t h'

/-- The certificate test for `N` with `F = l ^ (j m + 1)`. -/
def one (k N l j m a s : ℕ) : Bool :=
  force (Nat.pow l j) fun W => force (Nat.mul l (Nat.pow W m)) fun F =>
  force (Nat.div (Nat.pred N) F) fun R =>
  Bool.and (Nat.beq (Nat.succ (Nat.mul F R)) N) <| Bool.and (Nat.ble (Nat.succ N) (Nat.pow F 3)) <|
  Bool.and (Nat.ble (Nat.succ R) (Nat.pow 16 k)) <| Bool.and (Nat.ble 1 R) <|
  Bool.and (Nat.ble 1 s) <|
  Bool.and (nosq s (Nat.mod (Nat.mul (Nat.mod R F) (Nat.mod R F)) s) (Nat.mul 4 (Nat.div R F)) s) <|
  force (it N W (pm N a k R) m) fun z =>
  Bool.and (Nat.ble 1 z) <| Bool.and (Nat.beq (Nat.mod (Nat.pow z l) N) 1) <|
  Nat.beq (Nat.gcd (Nat.pred z) N) 1

theorem one_prime {k N l j m a s : ℕ} (hl : l.Prime) (h : one k N l j m a s = true) : N.Prime := by
  simp only [one, force_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have h5 := Nat.le_of_ble_eq_true h5
  have h7 := Nat.le_of_ble_eq_true h7
  have h8 := Nat.eq_of_beq_eq_true h8
  have h9 := Nat.eq_of_beq_eq_true h9
  change l * (l ^ j) ^ m * ((N - 1) / (l * (l ^ j) ^ m)) + 1 = N at h1
  change N < (l * (l ^ j) ^ m) ^ 3 at h2
  change (N - 1) / (l * (l ^ j) ^ m) < 16 ^ k at h3
  change 0 < (N - 1) / (l * (l ^ j) ^ m) at h4
  have hF : l * (l ^ j) ^ m = l ^ (j * m + 1) := by rw [pow_succ', pow_mul]
  have h6 := nosq_spec h6
  change ∀ t < s, (t * t + 4 * ((N - 1) / (l * (l ^ j) ^ m) / (l * (l ^ j) ^ m))) % s ≠
    ((N - 1) / (l * (l ^ j) ^ m) % (l * (l ^ j) ^ m)) *
      ((N - 1) / (l * (l ^ j) ^ m) % (l * (l ^ j) ^ m)) % s at h6
  have hz := (it_modEq N (l ^ j) (pm N a k ((N - 1) / (l * (l ^ j) ^ m))) m).trans
    ((pm_modEq N a k _ h3).pow _)
  change 0 < it N (l ^ j) (pm N a k ((N - 1) / (l * (l ^ j) ^ m))) m at h7
  change (it N (l ^ j) (pm N a k ((N - 1) / (l * (l ^ j) ^ m))) m) ^ l % N = 1 at h8
  change Nat.gcd (it N (l ^ j) (pm N a k ((N - 1) / (l * (l ^ j) ^ m))) m - 1) N = 1 at h9
  generalize it N (l ^ j) (pm N a k ((N - 1) / (l * (l ^ j) ^ m))) m = z at hz h7 h8 h9
  rw [hF] at h1 h2 h4 h6 hz
  rw [← pow_mul, ← pow_mul] at hz
  generalize (N - 1) / l ^ (j * m + 1) = R at h1 h2 h4 h6 hz
  have F1 : 1 < l ^ (j * m + 1) := Nat.one_lt_pow (by omega) hl.one_lt
  have N1 : 1 < N := by
    have := Nat.mul_pos (by omega : 0 < l ^ (j * m + 1)) h4
    omega
  refine prime_of h1.symm F1 h4 h2 (fun r hr hrN => dvd_pred hl hz ?_ h9 h7 hr hrN) ?_
  · change z ^ l % N = 1 % N
    rw [h8, Nat.mod_eq_of_lt N1]
  · intro t ht
    refine h6 (t % s) (Nat.mod_lt _ h5) ?_
    rw [← ht]
    exact ((Nat.mod_modEq t s).mul (Nat.mod_modEq t s)).add_right _

/-- `m` has a divisor `d` with `2 ≤ d < i + 2` and `d < m`. -/
def np (m i : ℕ) : Bool :=
  Nat.rec false (fun d b => Bool.or (Bool.and (Nat.beq (Nat.mod m (d + 2)) 0)
    (Nat.ble (d + 3) m)) b) i

theorem np_spec {m i : ℕ} : np m i = true ↔ ∃ d, 2 ≤ d ∧ d < i + 2 ∧ d ∣ m ∧ d < m := by
  induction i with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun ⟨d, h1, h2, _⟩ => by omega⟩
  | succ i ih =>
    have e : np m (i + 1) = ((Nat.beq (m % (i + 2)) 0 && Nat.ble (i + 3) m) || np m i) := rfl
    rw [e, Bool.or_eq_true, ih, Bool.and_eq_true, beq_iff, Nat.ble_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨d, h1, h2, h3, h4⟩)
      · exact ⟨i + 2, by omega, by omega, Nat.dvd_of_mod_eq_zero h1, by omega⟩
      · exact ⟨d, h1, by omega, h3, h4⟩
    · rintro ⟨d, h1, h2, h3, h4⟩
      rcases Nat.lt_or_ge d (i + 2) with h | h
      · exact Or.inr ⟨d, h1, h, h3, h4⟩
      · have : d = i + 2 := by omega
        subst this
        exact Or.inl ⟨Nat.mod_eq_zero_of_dvd h3, by omega⟩

theorem not_prime_of_np {m i : ℕ} (h : np m i = true) : ¬ m.Prime := by
  obtain ⟨d, h1, _, h3, h4⟩ := np_spec.mp h
  intro hp
  rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega

theorem prime_of_np {m : ℕ} (h2 : 2 ≤ m) (hm : m < 1024) (h : np m 30 = false) : m.Prime := by
  by_contra hp
  have hp1 := Nat.minFac_prime (show m ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < m) hp
  have l32 : m.minFac < 32 := by
    by_contra hc
    have : 32 * 32 ≤ m.minFac ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have : np m 30 = true := np_spec.mpr ⟨m.minFac, hp1.two_le, l32, m.minFac_dvd,
    (Nat.not_prime_iff_minFac_lt h2).mp hp⟩
  rw [h] at this
  exact Bool.noConfusion this

/-- All of `p + 1, ..., p + i` are composite. -/
def gap (p i : ℕ) : Bool := Nat.rec true (fun t b => Bool.and (np (Nat.add p (t + 1)) 30) b) i

theorem gap_spec {p i : ℕ} (h : gap p i = true) : ∀ m, p < m → m ≤ p + i → ¬ m.Prime := by
  induction i with
  | zero => intro m h1 h2; omega
  | succ i ih =>
    have e : gap p (i + 1) = (np (p + (i + 1)) 30 && gap p i) := rfl
    rw [e, Bool.and_eq_true] at h
    intro m h1 h2
    rcases Nat.lt_or_ge (p + i) m with h' | h'
    · have : m = p + (i + 1) := by omega
      subst this
      exact not_prime_of_np h.1
    · exact ih h.2 m h1 h'

theorem nth_succ {i p q : ℕ} (hp : Nat.nth Nat.Prime i = p) (hq : q.Prime) (hpq : p < q)
    (hg : ∀ m, p < m → m < q → ¬ m.Prime) : Nat.nth Nat.Prime (i + 1) = q := by
  have pp : p.Prime := hp ▸ Nat.prime_nth_prime i
  have cp : Nat.count Nat.Prime p = i := by
    rw [← hp]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have key : ∀ d, p + 1 + d ≤ q → Nat.count Nat.Prime (p + 1 + d) = i + 1 := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero, Nat.count_succ, if_pos pp, cp]
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (hg _ (by omega) (by omega)), ih (by omega)]
  have cq : Nat.count Nat.Prime q = i + 1 := by
    have := key (q - (p + 1)) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  rw [← cq]
  exact Nat.nth_count hq

/-- One certificate: `l, j, m, a, s` as in `one`. -/
abbrev Cert := ℕ × ℕ × ℕ × ℕ × ℕ

def small (l : ℕ) : Bool := Bool.or (Nat.beq l 2) (Bool.or (Nat.beq l 3) (Bool.or (Nat.beq l 5) (Nat.beq l 7)))

theorem small_prime {l : ℕ} (h : small l = true) : l.Prime := by
  simp only [small, Bool.or_eq_true, beq_iff] at h
  rcases h with h | h | h | h <;> subst h <;> norm_num

def cert (k N : ℕ) (c : Cert) : Bool :=
  Bool.and (small c.1) (one k N c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)

theorem cert_prime {k N : ℕ} {c : Cert} (h : cert k N c = true) : N.Prime := by
  rw [cert, Bool.and_eq_true] at h
  exact one_prime (small_prime h.1) h.2

/-- Walk through consecutive primes `c`, updating the primorial `P`, and test both primes. -/
def walk (k : ℕ) (L : List (ℕ × ℕ × Cert × Cert)) : ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true) (fun r _ f c0 P =>
    Bool.and (Nat.ble (Nat.succ c0) r.1) <| Bool.and (Nat.ble r.1 1023) <|
    Bool.and (Bool.not (np r.1 30)) <| Bool.and (gap c0 (Nat.pred (Nat.sub r.1 c0))) <|
    force (Nat.mul P r.1) fun Q => Bool.and (Nat.ble r.2.1 Q) <| Bool.and (Nat.ble 1 r.2.1) <|
    Bool.and (cert k r.2.1 r.2.2.1) <|
    Bool.and (force (Nat.sub (Nat.mul 2 Q) r.2.1) fun q => cert k q r.2.2.2) (f r.1 Q)) L

theorem walk_spec (PR : ℕ → ℕ) (hPR : ∀ n, PR (n + 1) = PR n * Nat.nth Nat.Prime n) (k : ℕ) :
    ∀ (L : List (ℕ × ℕ × Cert × Cert)) (c0 P i : ℕ), walk k L c0 P = true →
      Nat.nth Nat.Prime i = c0 → PR (i + 1) = P → ∀ n, i + 1 < n → n ≤ i + 1 + L.length →
      ∃ t : ℕ, t < PR n ∧ (PR n - t).Prime ∧ (PR n + t).Prime := by
  intro L
  induction L with
  | nil =>
    intro c0 P i _ _ _ n h1 h2
    simp only [List.length_nil] at h2
    omega
  | cons r L ih =>
    intro c0 P i hw hc hP n h1 h2
    have e : walk k (r :: L) c0 P = (Nat.ble (c0 + 1) r.1 && (Nat.ble r.1 1023 &&
      (!(np r.1 30) && (gap c0 (r.1 - c0 - 1) && force (P * r.1) fun Q => Nat.ble r.2.1 Q &&
      (Nat.ble 1 r.2.1 && (cert k r.2.1 r.2.2.1 &&
      ((force (2 * Q - r.2.1) fun q => cert k q r.2.2.2) && walk k L r.1 Q))))))) := rfl
    rw [e] at hw
    simp only [force_eq, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at hw
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hw
    have c2 : 2 ≤ c0 := hc ▸ (Nat.prime_nth_prime i).two_le
    have hq := prime_of_np (by omega : 2 ≤ r.1) (by omega) w3
    have hn : Nat.nth Nat.Prime (i + 1) = r.1 :=
      nth_succ hc hq (by omega) fun m m1 m2 => gap_spec w4 m m1 (by omega)
    have hP' : PR (i + 1 + 1) = P * r.1 := by rw [hPR, hP, hn]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h | h
    · have hn2 : n = i + 1 + 1 := h.symm
      rw [hn2, hP']
      refine ⟨P * r.1 - r.2.1, by omega, ?_, ?_⟩
      · rw [Nat.sub_sub_self w5]
        exact cert_prime w7
      · rw [show P * r.1 + (P * r.1 - r.2.1) = 2 * (P * r.1) - r.2.1 by omega]
        exact cert_prime w8
    · refine ih r.1 (P * r.1) (i + 1) w9 hn hP' n h ?_
      rw [List.length_cons] at h2
      omega

theorem n2 : Nat.nth Nat.Prime 2 = 5 :=
  nth_succ Nat.nth_prime_one_eq_three Nat.prime_five (by decide)
    (fun m a b => gap_spec (i := 1) (by decide) m a (by omega))

theorem n3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_succ n2 (by norm_num) (by decide) (fun m a b => gap_spec (i := 1) (by decide) m a (by omega))

theorem n4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_succ n3 (by norm_num) (by decide) (fun m a b => gap_spec (i := 3) (by decide) m a (by omega))

theorem start : Nat.nth Nat.Prime 5 = 13 :=
  nth_succ n4 (by norm_num) (by decide) (fun m a b => gap_spec (i := 1) (by decide) m a (by omega))

end PairCert


open PairCert in
/-- Consecutive primes from `17` on, each with a prime `p` and the two certificates. -/
def PairCert.table : List (ℕ × ℕ × Cert × Cert) := [
  (17, 0xa301, (2, 2, 3, 3, 3), (3, 2, 2, 5, 7)),
  (19, 0x1ecd01, (2, 1, 7, 3, 7), (3, 1, 5, 2, 3)),
  (23, 0x238c001, (2, 1, 9, 3, 3), (3, 3, 2, 2, 11)),
  (29, 0xd2eb001, (2, 2, 5, 3, 3), (3, 1, 7, 2, 11)),
  (31, 0x4b9ac001, (2, 4, 3, 3, 5), (3, 2, 4, 2, 7)),
  (37, 0x297eaa0001, (2, 2, 7, 3, 17), (3, 3, 3, 5, 7)),
  (41, 0x558a120001, (2, 4, 4, 3, 5), (3, 2, 5, 2, 5)),
  (43, 0x34a0d580001, (2, 1, 17, 3, 3), (3, 1, 11, 5, 5)),
  (47, 0x3be187800001, (2, 4, 5, 3, 3), (3, 3, 4, 2, 5)),
  (53, 0x1536bc518000001, (2, 4, 6, 3, 5), (3, 3, 5, 3, 5)),
  (59, 0x1935ca69c000001, (2, 4, 6, 3, 3), (3, 3, 5, 5, 7)),
  (61, 0x99fb8593e20000001, (2, 4, 7, 3, 7), (3, 3, 6, 2, 3)),
  (67, 0x5dd15a4b05b3520000001, (2, 4, 7, 3, 7), (3, 3, 6, 2, 7)),
  (71, 0x190956f4afb01a400000001, (2, 4, 8, 3, 11), (3, 3, 6, 2, 13)),
  (73, 0x2690fda8232f3bd600000001, (2, 4, 8, 3, 5), (3, 3, 7, 2, 3)),
  (79, 0x8346dde80cf66fbe000000001, (2, 4, 9, 3, 3), (3, 3, 7, 2, 3)),
  (83, 0x7262efef34a9db533c000000001, (2, 4, 9, 3, 13), (3, 3, 8, 2, 3)),
  (89, 0x2a39aa7a1736067dfec0000000001, (2, 4, 10, 3, 3), (3, 3, 8, 5, 17)),
  (97, 0x231919cb2d91042b5a640000000001, (2, 4, 10, 3, 3), (3, 3, 9, 2, 5)),
  (101, 0x8f93b894e804e0e1904dc00000000001, (2, 4, 11, 3, 3), (3, 3, 9, 2, 5)),
  (103, 0x4361c3f58fef31f5fb1626c00000000001, (2, 4, 11, 3, 3), (3, 3, 10, 2, 7)),
  (107, 0x1a0f85c88d8db349b41ba706000000000001, (2, 4, 12, 3, 3), (3, 3, 10, 2, 13)),
  (109, 0x11d7e4f99395b4a5198a20640000000000001, (2, 4, 13, 3, 11), (3, 3, 11, 11, 11)),
  (113, 0x4866f75491fc5870dc82d399780000000000001, (2, 4, 13, 3, 13), (3, 3, 11, 2, 7)),
  (127, 0x1779269dc5e6dfe93b44900e29a00000000000001, (2, 4, 14, 3, 3), (3, 3, 12, 2, 3)),
  (131, 0x39d9215077e8d5faf6449b17a24200000000000001, (2, 4, 14, 3, 3), (3, 3, 12, 2, 3)),
  (137, 0x38704ef6d19948c531f81315b5dea000000000000001, (2, 4, 15, 3, 3), (3, 3, 13, 2, 5)),
  (139, 0x3c3ee8ea91ff74f0a5cd43e06ce3742000000000000001, (2, 4, 15, 3, 11), (3, 3, 13, 2, 3)),
  (149, 0x17df1525c26b65abe8fda7fef99ef88c0000000000000001, (2, 4, 16, 3, 3), (3, 3, 14, 2, 5)),
  (151, 0x4279bf6267d90b081d909bb36459adc000000000000000001, (2, 4, 17, 3, 5), (3, 3, 14, 2, 5)),
  (157, 0x12400d954a9f0b73a290f347060efdc89d800000000000000001, (2, 4, 17, 3, 3), (3, 3, 15, 3, 11)),
  (163, 0x555977c717843a2a5128c0281cba77909b0000000000000000001, (2, 4, 18, 3, 3), (3, 3, 15, 3, 5)),
  (167, 0x1a50f24f2fbe1c3a588a003bf81de01580d40000000000000000001, (2, 4, 19, 3, 3), (3, 3, 16, 2, 3)),
  (173, 0x58e8810a1e6c196fe7a146f247cf968f50d2340000000000000000001, (2, 4, 19, 3, 7), (3, 3, 16, 2, 11)),
  (179, 0x13987f493960f8ffc7d306d0ed97e9cf7f1233200000000000000000001, (2, 4, 20, 3, 3), (3, 3, 17, 2, 5)),
  (181, 0x223373748e3a6b2fb30243e9551df9610ab8defe00000000000000000001, (2, 4, 20, 3, 5), (3, 3, 17, 5, 5)),
  (191, 0x6f2ba37c1de758fe0271d064df9c27d05c482f23c000000000000000000001, (2, 4, 21, 3, 3), (3, 3, 18, 2, 3)),
  (193, 0x138d44318488ec6078a1b3f682315338078303a711a0000000000000000000001, (2, 4, 22, 3, 3), (3, 3, 18, 2, 5)),
  (197, 0xedad68a37e13c416fbd6d5030d60620cc0567ecd79d00000000000000000000001, (2, 4, 22, 3, 3), (3, 3, 19, 2, 3)),
  (199, 0xc2cdb9f94b2c40e9df0dcc594df4521dc5bd6869bc4d000000000000000000000001, (2, 4, 23, 3, 7), (3, 3, 19, 2, 5)),
  (211, 0xb0c59e891854bb1a0e8d2fefec98bfbcde934a715980ee000000000000000000000001, (2, 4, 24, 3, 5), (3, 3, 20, 2, 7)),
  (223, 0x1b19309f0aa0c89c8fdf05977a783c6887c874cd3d9b875c000000000000000000000001, (2, 4, 24, 3, 3), (3, 3, 20, 3, 3)),
  (227, 0x47a36fad32e3db5bd4f1628a697de56b8064e57d26b799c960000000000000000000000001, (2, 4, 25, 3, 3), (3, 3, 21, 5, 13)),
  (229, 0x17124e0afdf836a393969edc6fdccc798d1c1c2690248058a200000000000000000000000001, (2, 4, 26, 3, 3), (3, 3, 21, 11, 5)),
  (233, 0x4db9dacad7f635814d7bb90d1e57557c8a88ccc33efdea88aa2400000000000000000000000001, (2, 4, 26, 3, 3), (3, 3, 22, 2, 5)),
  (239, 0x646c8958d95ba26442958efb2d5f85bb402a75d89521c0a7b4e8000000000000000000000000001, (2, 4, 27, 3, 7), (3, 3, 23, 3, 7)),
  (241, 0x1ab06a82b9961da231102bd359c8388b2282e17fce04283a8cb8d5e000000000000000000000000001, (2, 4, 27, 3, 5), (3, 3, 23, 3, 17)),
  (251, 0x5b5518fd6f4af2f195eb59455811377deff159998720144ced248c0c0000000000000000000000000001, (2, 4, 28, 3, 5), (3, 3, 24, 2, 5)),
  (257, 0x28df81ca66976a40c59225406d93ec7ab226f8791830bb110b10cebee00000000000000000000000000001, (2, 4, 29, 3, 3), (3, 3, 24, 2, 3)),
  (263, 0x205231949ca81e6af540467ac5e1ac486d6dee5b2120faa50cc70a400c00000000000000000000000000001, (2, 4, 29, 3, 3), (3, 3, 25, 2, 5)),
  (269, 0x6a5d0edded44842c28f91257eac459163a1589fd5059a454f8c28e270dee000000000000000000000000000001, (2, 4, 30, 3, 17), (3, 3, 25, 3, 7)),
  (271, 0x6d776b7067767d332119f220caecdc279c010c2a9c541a6a2f0bf76c885a80000000000000000000000000000001, (2, 4, 31, 3, 3), (3, 3, 26, 7, 3)),
  (277, 0x2211c4cd05dd95fdfb7b41dda6016c7afeb3b3d8446a85a3df209c67249c3600000000000000000000000000000001, (2, 4, 32, 3, 3), (3, 3, 27, 2, 11)),
  (281, 0x26908f8def3a85ff4515f86b0ef6f52c7c7c622d9b68be4183b0593b4d4e53fe00000000000000000000000000000001, (2, 4, 32, 3, 17), (3, 3, 27, 2, 5)),
  (283, 0x2dc300dd8c515f78d0b23fb064f448ebc0a9698a8994588bca58a69fb92ddb03a000000000000000000000000000000001, (2, 4, 33, 3, 3), (3, 3, 28, 11, 5)),
  (293, 0xdc11d208b08734b0f92db7a64a0f10182c299b24c2ccf09952d8ab3c249d39f460000000000000000000000000000000001, (2, 4, 34, 3, 3), (3, 3, 28, 2, 7)),
  (307, 0x87870d67d555f150fcdbbcf331c8e0b08c3255505f2b4f6e45835cd4c45864b99c760000000000000000000000000000000001, (2, 4, 34, 3, 3), (3, 3, 29, 2, 5)),
  (311, 0x902ef26b53e284052e61bef6ff18256dab3841b355a5f013c37ce867650386cede0a400000000000000000000000000000000001, (2, 4, 35, 3, 5), (3, 3, 29, 3, 7)),
  (313, 0x10a98183b79a0286b581dd5fc4d33b1e9e4cc60ed49b6a2464afa9694c8f74d425e5828000000000000000000000000000000000001, (2, 4, 36, 3, 11), (3, 3, 30, 2, 5)),
  (317, 0x7d0d975433428a202c101f6637c2eb0f9e1ed854b8bd2830b4a3167c19a72cc44869d2ee000000000000000000000000000000000001, (2, 4, 36, 3, 3), (3, 3, 31, 2, 11)),
  (331, 0x1bdcdb302d7cdac603dd71d4e0ae95677f7b8e2b5ebca8c632ddfcf1e25b47fbb371d25a4c0000000000000000000000000000000000001, (2, 4, 37, 3, 5), (3, 3, 31, 2, 3)),
  (337, 0x27fb9a21d9416c69520621b3008feeac09f51aab1c5ed5e0e08047897ee68f5725c9de9c99000000000000000000000000000000000000001, (2, 4, 38, 3, 11), (3, 3, 32, 2, 3)),
  (347, 0x11dbccaedc6f258e8442d378e64ae9ac6ba1bdff6045d289656a573410bef338b43e9a547ab1200000000000000000000000000000000000001, (2, 4, 38, 3, 3), (3, 3, 32, 5, 3)),
  (349, 0x2979aad3b1aabbc6a61412a9e915b002adeb58ed04a09061c921158152a9b2dd9e9277ecee1ede000000000000000000000000000000000000001, (2, 4, 39, 3, 3), (3, 3, 33, 2, 5)),
  (353, 0x14ab5ed93ab6fa497b415fa0302a7e485697fc6f1e413fc295d808d18904532a2f017da8b107e00000000000000000000000000000000000000001, (2, 4, 40, 3, 3), (3, 3, 34, 2, 11)),
  (359, 0x73c301836dcf42d39d5d667e0be20c97f240f90c6203a290331b72217cee6180757ad8eee6ae3caa00000000000000000000000000000000000000001, (2, 4, 41, 3, 3), (3, 3, 34, 2, 5)),
  (367, 0x9106b80ae54ea1083d93bec5b1418e10d305f65f93a48bd4b366d543d2137feddebcda7030985c29b200000000000000000000000000000000000000001, (2, 4, 41, 3, 3), (3, 3, 35, 2, 3)),
  (373, 0xa45203131078805ac1b47f43125eb11a0935b05d9af1af77dcc6737fdf7e68a69d26e35e558f284f1e6000000000000000000000000000000000000000001, (2, 4, 42, 3, 3), (3, 3, 35, 2, 7)),
  (379, 0xe686507ff9dbea5d3d7e4149dcd261f1a53247c4bf9f2a47d8d206f25a2859ca7df0e384eedf9428271e0000000000000000000000000000000000000000001, (2, 4, 43, 3, 5), (3, 3, 36, 5, 3)),
  (383, 0x19d22c364a2f55cef50d29ad9e18c498b912a60bf74cea80a07a5a1b85b02828d2527778dfdb8d93b6b1b860000000000000000000000000000000000000000001, (2, 4, 43, 3, 3), (3, 3, 37, 13, 3)),
  (389, 0x11ad389290413f95e914ec5da129ef8ad58a5b1a56f6f189f3def82b72a67cdba78e9a18df69daa9ccae153a00000000000000000000000000000000000000000001, (2, 4, 44, 3, 7), (3, 3, 37, 2, 13)),
  (397, 0x66b0c2d052f98d76afd6ecdab593f5451223f2d4082e54cd3e9010e6475bc4c841d1f01eeabd7bba086d1b170000000000000000000000000000000000000000000001, (2, 4, 45, 3, 3), (3, 3, 38, 3, 7)),
  (401, 0x4a6677aff9ecd92ac8aef893d1d1f6c852e08bdff8ea423f5094e6460098cc3308cde38e92d9f201c5e8561c4c0000000000000000000000000000000000000000000001, (2, 4, 46, 3, 3), (3, 3, 38, 3, 3)),
  (409, 0xd122012e116d651ace0e38640a568f3d1e561f2590647179afce18271c5acea31edae5b5c55700a0dd1947e1632a0000000000000000000000000000000000000000000001, (2, 4, 46, 3, 3), (3, 3, 39, 2, 5)),
  (419, 0x1d374e4b00dc489d4d0bbe13f88e58f00e6abb3e7bdedfe4945bf061004b3dd9e9577b091e9595a53b49ebaceefb9800000000000000000000000000000000000000000000001, (2, 4, 47, 3, 3), (3, 3, 40, 3, 5))]

set_option maxRecDepth 100000 in
theorem PairCert.table_ok : PairCert.walk 150 PairCert.table 13 30030 = true := by
  decide +kernel

theorem PairCert.six : OMA.S_oeis_a094709.primorial (5 + 1) = 30030 := by
  have g : ∀ i c, Nat.nth Nat.Prime i = c → ∀ P, OMA.S_oeis_a094709.primorial i = P →
      OMA.S_oeis_a094709.primorial (i + 1) = P * c := by
    intro i c h P hP
    rw [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ, h, ← hP]
    rfl
  have z : OMA.S_oeis_a094709.primorial 0 = 1 := by simp [OMA.S_oeis_a094709.primorial]
  have s0 := g 0 2 Nat.nth_prime_zero_eq_two _ z
  have s1 := g 1 3 Nat.nth_prime_one_eq_three _ s0
  have s2 := g 2 5 PairCert.n2 _ s1
  have s3 := g 3 7 PairCert.n3 _ s2
  have s4 := g 4 11 PairCert.n4 _ s3
  exact g 5 13 PairCert.start _ s4

theorem OMA.solution : OMA.R_oeis_a094709_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n h1 h2
  exact PairCert.walk_spec OMA.S_oeis_a094709.primorial
    (fun n => by rw [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ]; rfl) 150 PairCert.table
    13 30030 5 PairCert.table_ok PairCert.start PairCert.six n h1 h2
