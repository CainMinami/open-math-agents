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


set_option maxRecDepth 100000 in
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
  (419, 0x1d374e4b00dc489d4d0bbe13f88e58f00e6abb3e7bdedfe4945bf061004b3dd9e9577b091e9595a53b49ebaceefb9800000000000000000000000000000000000000000000001, (2, 4, 47, 3, 3), (3, 3, 40, 3, 5)),
  (421, 0x100e9bc068dd802309147a3d81826480c107e9a0965afad5bc1074bcdda7316ca2ca8af534c1f52a57fbee8ddd957ba000000000000000000000000000000000000000000000001, (2, 4, 48, 3, 3), (3, 3, 40, 2, 5)),
  (431, 0xbe20de63957bbc15f8006432007f1d76704bde14e71a33d188c13a6b9b99c731b02e944e29773c16ecf4b4e1d46679bc000000000000000000000000000000000000000000000001, (2, 4, 48, 3, 3), (3, 3, 41, 3, 7)),
  (433, 0x16af4cbd2a5ee12042bd263f484b606ef7e1a66693dd90130a7004531bb49759aae28e76b042806deeb2047483f0dd73d80000000000000000000000000000000000000000000000001, (2, 4, 49, 3, 13), (3, 3, 41, 2, 3)),
  (439, 0xb9fe701befe1bb1be0ce5a70a2371ec42f78d5dc9cc6d4795e225c472af5b0b10f5dd60c40a76c48770596c790bd521470e00000000000000000000000000000000000000000000000001, (2, 4, 50, 3, 3), (3, 3, 42, 2, 19)),
  (443, 0x10708a9a717f053e4f9b7f70d652007e54e8ea5888536c7f5de899775f8fb8b295846f68cbc60b92a92cd9a964e198d8929ba000000000000000000000000000000000000000000000000001, (2, 4, 51, 3, 3), (3, 3, 43, 2, 3)),
  (449, 0x23b8174db08d7ca189b21abbc612cc552644fe2d1c27f4c6713c5e5c88bb8b9c442c9074f4621e6146f16a7285a56a5960cf6fc000000000000000000000000000000000000000000000000001, (2, 4, 51, 3, 3), (3, 3, 43, 2, 3)),
  (457, 0x45b589660e499f999865feb18f4a68f6b89233935a6cbeb9d4723a35c628eca926dfd4277afa70b1ae841af1a2c2b6f5fa10bc900000000000000000000000000000000000000000000000000001, (2, 4, 52, 3, 5), (3, 3, 44, 2, 5)),
  (461, 0x1f54ad7b4f75b65ac30f3eaa2fe86e78a28cb79cdb0b29d31c0e9d4460061721b3ee65f221601f72fd9d6334625091f8770bb26bc00000000000000000000000000000000000000000000000000001, (2, 4, 53, 3, 3), (3, 3, 44, 2, 5)),
  (463, 0xdc6ea4577ddfacc3f31029e4e95116d5334d8a72fd2ad28d9cd5b9e84af06f6b8d1c1475a0af6cf878ccaaa5ff7b207bf5adb9b5a8000000000000000000000000000000000000000000000000000001, (2, 4, 54, 3, 3), (3, 3, 45, 3, 7)),
  (467, 0x666799271ed1efcb51d9ea23d1cccdacb396b96d0b979ad09229b67eacb8738ece809fc3c37c47eec10d25e71c6a2827c126ff083302000000000000000000000000000000000000000000000000000001, (2, 4, 54, 3, 3), (3, 3, 46, 7, 5)),
  (479, 0x2eb697c130f4d93676d9f736c6ba3a27254ed7fac70c7583eab37310cdd637545b23239e2012affa92bc8cb3f5eb86f607d8b6db5bc89c0000000000000000000000000000000000000000000000000000001, (2, 4, 55, 3, 5), (3, 3, 46, 2, 5)),
  (487, 0x2f4b8e133d6cc617c864fccfacf5e7079f2ea86d0a1d0906bac5efb4968283ff2add0c7e8b697b9e599586bb0beff87f41e5f02e71f398800000000000000000000000000000000000000000000000000000001, (2, 4, 56, 3, 3), (3, 3, 47, 2, 5)),
  (491, 0x614c105b0ccdbf1e95e62372468e7f9d3aaf0f65f4d338b80bed55c39e9e1882213e22660dd33e64ad0dcf7a22b92d772a14a86761ffecb4000000000000000000000000000000000000000000000000000000001, (2, 4, 57, 3, 3), (3, 3, 48, 3, 5)),
  (499, 0x1629cad72c9bb3ef6c9135bddd019d85fb98b63c2fe7d5a5bef37fe27b43ed84b01e7b02ae8f4ad7fda4c33880656aa7a5a14e1a18114bcf55a000000000000000000000000000000000000000000000000000000001, (2, 4, 57, 3, 5), (3, 3, 48, 5, 11)),
  (503, 0x274668767aa5feab60540e063543c27010cb77c063c668912b4854f5f719a3bfe6e08b50cf39c3c3bb884d749cc2ba8080f842f8791476568100000000000000000000000000000000000000000000000000000000001, (2, 4, 58, 3, 7), (3, 3, 49, 5, 5)),
  (509, 0x3025a144cae45d5fceeeba5f029c6e774939b380ef9b7f995e1cdfb58b9c4b0f6248c96aa219bf79bc2918b7b362d62189a4204a9dd1b2e3e59e00000000000000000000000000000000000000000000000000000000001, (2, 4, 59, 3, 3), (3, 3, 49, 3, 3)),
  (521, 0x3d54a29d773caf009895fd4ac3ea3506b719991e9d29dd08a7fb74595e7723e22e3811db56f056836b05c1533fddc213d819338fadc5b819d80476000000000000000000000000000000000000000000000000000000000001, (2, 4, 60, 3, 3), (3, 3, 50, 2, 3)),
  (523, 0x4840e38eb2aea2d55705835af38dfd6e3c8d5b72f20b362cf780e09056a3ea1918033eb1bd08e34b760c58dbd8d6f4a9e1c57a2fc514b4a2bfcb5fae000000000000000000000000000000000000000000000000000000000001, (2, 4, 60, 3, 5), (3, 3, 51, 2, 7)),
  (541, 0x1aaa978fa7f1c5ea4ad357bed671da6bbc039a760d0bceb833f0a6d7b31038659ccfd910f69fe5f99dfe72c8fe2e0b1c8802577d1a99de15d929c715620000000000000000000000000000000000000000000000000000000000001, (2, 4, 61, 3, 7), (3, 3, 51, 2, 3)),
  (547, 0x2910f7ceab405622dbe3be50152a8df87aab303dee867ae04364bb9de7123e681a29003d2d1794034da6d244a3eb69fadf6ccd85dfaf28ac4e055b0bdba00000000000000000000000000000000000000000000000000000000000001, (2, 4, 62, 3, 3), (3, 3, 52, 3, 7)),
  (557, 0xe0a07129d26fb903cff4bb5f593dfcaf92616293128ce6bf3b65a2b3b74693df9e0da61bec06191bb717abb236c5664c3a69050e58e718824ed4460066fe000000000000000000000000000000000000000000000000000000000000001, (2, 4, 63, 3, 3), (3, 3, 53, 2, 11)),
  (563, 0x1f9ae959aa5fcf12fee2f08af2191201786e4eb4b1468bea722f717eb39918b1c423da368a91e995ad68dc4649310f0a3ec68adcd3df023a144b6d6ba5f1e6e000000000000000000000000000000000000000000000000000000000000001, (2, 4, 63, 3, 3), (3, 3, 53, 2, 11)),
  (569, 0x1fdf55e83c90724378fe5b00177045fd923fd9aa66aaf0aced9303e94955d54551e71f9ea50a4fb7b8837f9a28d848a2ea34c91a88681c063a39d627435166be0000000000000000000000000000000000000000000000000000000000000001, (2, 4, 64, 3, 3), (3, 3, 54, 2, 3)),
  (571, 0x8bb8633581681d4a07ad01ec3759f08bce617ae306d655325ec944c2ff8c5902bf9100c5fa5e998750bd7f0d8bed91f34eb877cac6ec2be5dbefe85a8d2062c00000000000000000000000000000000000000000000000000000000000000001, (2, 4, 65, 3, 5), (3, 3, 55, 2, 5)),
  (577, 0x146bae4503880532212567478778cadfa7e9e89624c193bbfd03dca2945359585f12c12745b9b235fadfd1ff305e86bc0d4c8643c7278f5436fffa4489ba888f142000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 66, 3, 3), (3, 3, 55, 2, 5)),
  (587, 0x1bf8b64f04ab6992cf14c7a63fdc7a1c5524ed98ff8952748560a186e251e3bba4383431d6dcb8d3dd88e89eef4d9bf03dd23b51e502e848b5b90ea0e281606ceb89a000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 66, 3, 3), (3, 3, 56, 2, 5)),
  (593, 0x363fcc9591cb75edcf89640d23dc0d9906a867de70e713630edc92b1ffde5946a18f8dcac8239515a1474303c02d7560c7c7d838c929c6bc51cb80a0431b3e070a77f40000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 67, 3, 3), (3, 3, 57, 3, 5)),
  (599, 0xc4a6abb4198fe1b4cf3aca4c477437e8d79998fbae249f2c5ffc788bd7a2ac48e3cb322593020543c04df099732bb368b7425da3efa55d01ee2095e2b5b33bd5fd11c2e00000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 68, 3, 5), (3, 3, 57, 2, 3)),
  (601, 0x27d37f68bea48a0cfd71ec616f86562a761e77fb4d5f5650fcb472273b2daf7239a805206b1df280405973be2abf5261313c4f19cf42a6f0878e25f9fdb2d4b3295fc2c94000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 69, 3, 11), (3, 3, 58, 2, 3)),
  (607, 0x41b2b6e0bb428b37eeba774da331e6f8b784c73623288a7d53a5255e60bdeb6628bc419ba2899c11fb1edb770f18d0a49d27b5ca315c8bce1a6eb8cd2da5976d70d62ab8a5c000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 69, 3, 7), (3, 3, 58, 5, 7)),
  (613, 0x792158c15fdc5624152637c351840aca0a0c7312ed07306269dc56c1759989fdc66c7c98645e734b7b424e07df1647257f44f3adc972da135f1086588546a339ee29b91df120000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 70, 3, 3), (3, 3, 59, 2, 7)),
  (617, 0x2058c54f64be6b09de521428d6cea52aa83b5e431c9f58d49086ae24d2712a2ca7aa625bc5946f082e2b8b0f5a5312784535878dd9e9458a680170e7c768ec66eca361b47c853e00000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 71, 3, 3), (3, 3, 60, 2, 11)),
  (619, 0x496ff9e83cba6170388649e4fc01c8841353beaba2bad249e8f32f89870fc2bf9860c1c7509e518c909ae5c882a29e64a4f6b261c459c13bace0338ad00687945adfb57db9e8232000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 72, 3, 3), (3, 3, 60, 3, 11)),
  (631, 0x70d5f5c6711ae423ebf20ed589ad387bfbff0f4d0286f9ecb1b9d434457d019fd919b2a8aa67f8a7ea09ddacb3b9321ce1a3c4c7d2aba65d5d29d030090eb9309f36494e97861ad00000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 73, 3, 3), (3, 3, 61, 2, 3)),
  (641, 0x1b0fd4a6c6af91e0c585dea5e052f94ab8ba41f3d69838f022caadf2d6c862303b1564d113634f8aed1122cd3cc5b731682b3c7e90ec1fa3e981095db52cf82a9ddb04219c3ee4c45640000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 73, 3, 3), (3, 3, 62, 2, 5)),
  (643, 0x41462963ff913c861356f51a23bdf0ceed887c0db9e862c5a27d0eb7e75ed75122056dc5943353f765375eeb64aec2dedff1bd797196ca14ca5ab81be68908fcc2372a4ac3772e49c74a00000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 74, 3, 3), (3, 3, 62, 2, 11)),
  (647, 0x7cef7c73abce98a921f2dc9e973d55a4bd40d7cd76164f3beb53db775d9dcb1c8b250163c21751a114e8670e7ee2592758d26a216c7270c3c03b6c4c9e05bcc9deac0a953c40ba2601f6000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 75, 3, 3), (3, 3, 63, 2, 13)),
  (653, 0xee379e3ae0c80222c5a8b68a4ca3658f9ac03c393950daa7d93ad748a62d8c4b732a0af13a9f09c2eea35097b688b444cb36a6760d82a27324df095522d2134d1bb69bff51d573c657a2e40000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 76, 3, 3), (3, 3, 64, 5, 13)),
  (659, 0x5001af11f987c00a2f5114d32f950f0e67e4eda59da6cee2816533e1572b81ee64fa2dcb44e21dc239aaf9592540ae9f7bb229c504895321da052fa5166d907ecb84cae78e66a98bd9ddbb0de0000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 76, 3, 3), (3, 3, 64, 2, 3)),
  (661, 0x1778b834fb01a0ec988db0e2f37139535463b289ae027498864d0947f2acf9d806d1a0de06470b25529e2d475f22db9c84b30d36d5970dc9cb4934a9ef16336b62ae189fe7f6a9e0ea515c32fe00000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 77, 3, 7), (3, 3, 65, 2, 3)),
  (673, 0xf8ef7d4cee8ffc7cf17a755c1607062866b76980d6b20ea293f4f7a1d215bd18c0653d88290aa83583cfb9d644a23b5110d5280009ff33925a7ac6fb1047cb6e05a967d5d8ad07d5ff588ed430c000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 78, 3, 3), (3, 3, 66, 2, 5)),
  (677, 0x16ee27c5003c664fde3d38e34e024d6ca1649d04dfc132ed23de56f76264a49c0b7dfe50e35eab38c07aa2a841cfee5ee9a56d116ffab8ed3b0f31ea770260e34bb676ec670af62ccb91d91dc76220000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 79, 3, 3), (3, 3, 66, 2, 5)),
  (683, 0x5011389c55056a0902fb01446d51ea7322855400a384ed5bdd8c68428a4c81e7ef9272e1c2b9b17300a814a395c375c780a619fe6a2840fd569179024f59deec02fcec359762b54b2d11d52a6366c400000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 80, 3, 3), (3, 3, 67, 2, 3)),
  (691, 0xaf5cb2316ff57acbba38153a72d341feaecb6ff578f3674779fa9869a491ae458f0c67e01872e903b2cd0e4148de9240ff90f270099575664469fe5736671755c03dc521b3d2edb3b7f47c733c7883c800000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 80, 3, 3), (3, 3, 68, 2, 7)),
  (701, 0x71a1d6e3006f266777302174d8a5642040f6009a80631ca4996f46f8b49dea562fe8d3ad6453c84fb146f0ccd81ecd8323ef63ae3684bd8b56243849a5af73a493b551d5a65772c07f74bdce3920a1fc3e000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 81, 3, 3), (3, 3, 68, 2, 19)),
  (709, 0x14d4e2df45ba2361f16a12cae68c94d02722ee82058f02fdbb297087835d6002787acc68f44e8ef8f79cd4e2613ebd9de96e9ed2b258a2b265bbb45576c08753490a96ee6340a815883a411319fb9daa0e720000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 82, 3, 5), (3, 3, 69, 3, 5)),
  (719, 0x155a727429240496539ac3c300fc1fe80b70d48a61d999991b61d5b01c30851520c683a92d4b414ac8b46fdd0eebb04fe1bdec6a54e2ca11e019c21fc96b531009b41e23d44c5dcb1de393edbd0c3e84c020200000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 83, 3, 7), (3, 3, 70, 3, 3)),
  (727, 0x34ce0b8cb5625e4fbcb573a23d4cc12856219b1222d70e33a3d14b4eff6909291782c5a3eb1caf9b6627e41c056ba42d26580061bafd3d26c0d7bb06c88509946b2373e691b04e5e10e7965bd05407fc0cf6e4000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 84, 3, 3), (3, 3, 70, 2, 3)),
  (733, 0xcb95a87c35c045e5cf55d797d3447123f6cf23a9162e7bb8f88386b10e8b48ecc6372a65a0965b84a5ec153cdea01eec69a830398b7ab19ae2d651156aef10dcbc9d1989ea36559f938cc8238f77aa6b1d9d1a2000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 84, 3, 3), (3, 3, 71, 2, 7)),
  (739, 0x54a4128b221c2971db2cf04789e3a0d7c4679c5a98f2ebe87f62db7c0251d564b5b2126f0ef269fa97dfa1580334664547aa0832f437d269c92a18150d8c2e968631eb9fa70acd1b8eec29a579aa9bb8cfd0d0c3d40000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 85, 3, 3), (3, 3, 72, 3, 5)),
  (743, 0x6367fc7ca40a1cb1af631b773a128b5b7ee946004a2bac62bd11fc192b7207dc9b345a46905741c0d94f6399fc284439253b3f240d634ba19b206507a1bb454d75f710f6f10b7dd38bf4367afca841bc1f14b819d2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 86, 3, 11), (3, 3, 72, 3, 5)),
  (751, 0x1c2b7f7942248b418edd1522e210b906009234d6305bd06c7beafbe2e3475c77b7e4d1217b7f79062c60b96827116331fbc5bf8d691127ecbcd6f279fe891d721c64ec02a89a9538545f8f432e6f35835dd191d7624b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 87, 3, 7), (3, 3, 73, 5, 5)),
  (757, 0x5a103f3166142f47175b277e233886cd34f3d31fcc001eb0e366f5e82e9ff1853dd07ec0fca1f9a4f9de0af7f9b1eaf1a33d634fbde8532a5241b05c2d2f1800e1dc1ef991cbb5fea38b4c0cffe56abd449eecf0b1180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 88, 3, 7), (3, 3, 74, 3, 3)),
  (761, 0x5434a49dbdbbc332dd1fc891668d94d5726a3f69b1c5fa29fd4d4939ab6d46c0210a0638d8c29a8bedfb79feb714c051fb9f379c0fee10b5969c40b29e5c9ab71bcc9e204a83f8d8456a14284b848283637d3dcd9f4327580000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 88, 3, 5), (3, 3, 74, 2, 3)),
  (769, 0x1496759e4469cb7b76ab1db3dd7daf1a20af21c78cade05a783f7082d8cca9998ede3ba31528205dcbe11a5d6f9ee0b787d18971b63f3ba84fae02547cddab205627471f428fdf35d78a594bff1074fd3cf9f60cfae28efb0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 89, 3, 5), (3, 3, 75, 7, 7)),
  (773, 0xcbd53044b9edefa0a8ac4ecd9b1444345ac8aa69564faeac049490cb97782dfd5e9400bd1ae14a6fabd313827c6e6c18a72e8a250db8609e2d30ec65bef9081467313530b2cc8388ad0d58c334133fe2342b48e033b2d1d8d8e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 90, 3, 5), (3, 3, 76, 2, 5)),
  (787, 0xae9bc795812e43bf24aeec3aa7874b1ae0b89ab6180d8c3896eedb5403902f8b4b798f872da6ed55709c5b31e5e230d2960c273debd2f66fdbe1b1e3d274a5b6a9dc5c2f5f1017fd10aafed55640a63b77521c0e3e5d93cae6c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 91, 3, 11), (3, 3, 76, 2, 3)),
  (797, 0x3f4abaeb1f6302cdcf4ddf58228b8fbe5ad358a968bb5eda5f36ce358a16ce10fbb8e2c0737de5a771afb13c903d3eae19fe166c60811666d41f702bf93022ae1e224c676696b7063c3d8c8d01bc11f43bb9a05afef4bf1ccf4ab800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 92, 3, 11), (3, 3, 77, 2, 3)),
  (809, 0xa0072eb932de753872f28c61e90d176cf237429c0649896256507ed3d51b34337c2d2e559a7431d09e7f4f849dc068e04890875b4023eab325e5b5c484a2ff2a1f6a1d482b05798465240944241e880416db1aeb01ad1ddd6f11d4f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 92, 3, 3), (3, 3, 78, 2, 5)),
  (811, 0x51ca872a9338264129da128254df68b185b1922d610a29f6a97bc395349d7d751f72806689dc514fc98a1d35b16101f0e7412b957fdc3caec3ec3bf49ece26561595d41cef85ba86df4e11a5a8d327090755bf10e71e3d0dee00ab5fe6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 93, 3, 3), (3, 3, 78, 7, 7)),
  (821, 0xeca048aa6d580dfa617f88d3525b01466c8386bfb10613dc8f0b0aa6eca5dc8d2060cfc3cb822ceaa0912b81fb918aeb51b546653478be8c83141d3b6c276e64d1946f8b2277ab708c0abc0faa037210b0a3e3034f4a3fa434397983b940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 94, 3, 3), (3, 3, 79, 2, 3)),
  (823, 0x19c38e0c1df317e5aea8b291e4e30d08f52fb6daaecfefb3e944a7caa26f35b70e88374642f3ad8416489440c001656418df90f17f01b055ec08f7d3b76c77d395f756d1d7a7b8e08ba096e7ac74c9fa05899ccfcc64397fc47d58f5ac4b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 95, 3, 3), (3, 3, 80, 3, 3)),
  (827, 0xa72e0afb766c53478a77267c6f9b757bffe8bd2f22ee47082e6750796a1c7de7ed71d3cca98d7fb390f0d38656361abebfc1131811cc101473b9904630baba8769e922fe607cbcdea6e6524f25dcac35f9aab106795d2a231e274e688715c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 96, 3, 5), (3, 3, 80, 2, 7)),
  (829, 0xe985e3160f01d352e2573405e1a2bac287ef1441422b3a5daacfe3bf8831eff87b675acb03b63fe5352acf9ec6dd50f76030d0b8ec0431a66c075153eaa9c99d81bb752cb5fc93217a60120f43818e797f0553c52b4c9e30d5eb8eae39c039e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 96, 3, 3), (3, 3, 81, 2, 3)),
  (839, 0xf2179eb225c6bdc5dfa5b3d673d22b7c64b3803d80def460d05b06e4126033a7c61ec6787da1e791f8f25c8c72d05d3f13fbc2660e09e21436f8f12b77f232e0f241f8064f91fe0f243f49ce7fa690bceb6a73ba0b4cf98f65516b70a5890a0dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 97, 3, 3), (3, 3, 82, 2, 3)),
  (853, 0x100db6eb75d8d14c34a209b228826e8ae1df3a4c802c32992e3d917d469278359a8548e108db31df4fa4a21e250ff76afa7ba8892743735d0dca2eae6822720c8ddd97d5245af4719483769c257c751c87767f8c1cb6b78312bf272c74d4632f453000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 98, 3, 3), (3, 3, 82, 2, 3)),
  (857, 0x2b5c47d8e2e2f6523ad0707b393b755c336d3e475ca94d9ecc686bdc7b1026cc9a6b2515567dfda5253815677e7ba62bfc4a857fecb8fd2901c2ee2850acc90ab8843e9c786d36c9fa5b73bc40bd7c93091404cf784e35ffb58c88fc1833b814cdeaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 99, 3, 3), (3, 3, 83, 2, 3)),
  (859, 0xcb85ed008c930dfa76666ccd2b2c37295d21d668fc8186efae6368f530d71c1e5bfc3f385207555ecbdddafca1a9fb8b32dca4773e406278dbe07d00d8e1a7ce151086e13cfb5a701ad082735db1f2a67ac5e3dbe363d3b295bfaaa84ff4a44e9c85480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 100, 3, 5), (3, 3, 84, 2, 17)),
  (863, 0x5daafb0f17f4d8cf0519599e041a032515eed76dd8f5f255217aff2b51972ad3aef406fd1e3e93ead7e2c43c073549918850f25e236a3d9b559dbebcc1e522f76488601d2e03b1f50db37b32b383fa448850a2412da5e8a1a12d8dadfd14041c5ee4b96a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 100, 3, 11), (3, 3, 84, 3, 11)),
  (877, 0xc5ac29edaee0421784394e8eaa29d40f2146eeaf2b792da5d488796f044830a6902e307ef63de524137d840216ef0c92b4a0741a5bdbe9b00d20028cbf049a2d5717deeaa6a1358af005a33662e08cbc00faa900ef345e46a63a308d7db32dbbf94d3b647400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 101, 3, 5), (3, 3, 85, 2, 11)),
  (881, 0x2908735ffd72fc1e3d65b7e7498b7dd5e05fe48478d72b8bf8efb3c70b545a67bd82bf7791df12d73e331564d0af939d79c1055b61ecc4bc58058cf8c31e1254f28c1d47404ec0d34733c50404d9a8612790c809b41a355e93592627f7014ad127b7d08d2e78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 102, 3, 5), (3, 3, 86, 2, 17)),
  (883, 0x5b99e9f12de214b6b269d00c41d2b9f8efdb3cce2f620cc0b8f83be468f7b7b85ae556b8eca6d61f04e3201d7081aa49606e8a186bfec35c61876bb7708f9cbf25b44b5650c5b61137540614b05257880c4c87ecf6b4a3d644341b96d8efa5ab66882c279ec7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 103, 3, 7), (3, 3, 87, 2, 11)),
  (887, 0x114efd33249e21ac7f04e7f70305809a4109f5724749447097b3532e356f36c5a8c5b4df57a7488a9b83baecb3954cf3ee2c729911890d28e2b4a82c1d3b996043b2180b31c3d99f86f43f6ac2ac2af45a2a1f528a32fac58751045b0cb1ca4918986e92089a0fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 104, 3, 3), (3, 3, 87, 3, 11)),
  (907, 0x453802abc217227f8d2cd385aa2d11f21ee9a2d3e3c8773ba30fb4283bb51fbd608928f1475e3f016316fd6a7a1637aa653686d657347be0c7475011df889c89c031986fc84f6640d0801d686561eeb7b98460a7b2fbd015abc7fedbd9a456a3f56dbcc6cf88e299000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 104, 3, 5), (3, 3, 88, 3, 3)),
  (911, 0x190bc4170c93245b546aad2dd0dfb4ce1e2462c104fef590ff59d48dcdb20dcbb57d8473f5ae8b982b66687e530d83080273dc52198ab710d4575eedf55b1070a59fc33339e1339907b402c7eb3bb142149a1bd37a5a9845f6d2f0ef70310164541c659638593cbb9de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, (2, 4, 105, 3, 3), (3, 3, 89, 2, 5))]

set_option maxRecDepth 100000 in
theorem PairCert.table_ok : PairCert.walk 230 PairCert.table 13 30030 = true := by
  decide +kernel

theorem PairCert.table_len : PairCert.table.length = 150 := by decide +kernel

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

theorem OMA.solution : OMA.R_oeis_a094709_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n h1 h2
  exact PairCert.walk_spec OMA.S_oeis_a094709.primorial
    (fun n => by rw [OMA.S_oeis_a094709.primorial, Finset.prod_range_succ]; rfl) 230 PairCert.table
    13 30030 5 PairCert.table_ok PairCert.start PairCert.six n (by omega)
    (by rw [PairCert.table_len]; omega)
