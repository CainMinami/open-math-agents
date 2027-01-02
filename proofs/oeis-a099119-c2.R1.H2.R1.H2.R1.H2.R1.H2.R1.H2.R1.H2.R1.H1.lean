-- Credit: @CainMinami
import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace A099119M40R10

def B2 : ℕ := 2 ^ 36
def B5 : ℕ := 5 ^ 9
def B : ℕ := B2 * B5
def M1 : ℕ := 3 ^ 18 * 7 ^ 5 * 11 ^ 3
def M2 : ℕ := 13 ^ 3 * 17 ^ 2 * 19 ^ 2 * 23 * 29 * 31 * 37
def M : ℕ := M1 * M2
def lim : ℕ := 3364981
def invB2 : ℕ := 1681241
def negInvB2 : ℕ := 271884

def psDesc : List (ℕ × ℕ) :=
  [(37, 1), (31, 1), (29, 1), (23, 1), (19, 2), (17, 2), (13, 3), (11, 3), (7, 5), (3, 18)]

def ps1 : List (ℕ × ℕ) :=
  [(3, 18), (7, 5), (11, 3)]

def ps2 : List (ℕ × ℕ × ℕ) :=
  [(13, 3, 751202), (17, 2, 804228), (19, 2, 1850329),
   (23, 1, 169837), (29, 1, 471444), (31, 1, 1890121), (37, 1, 316723)]

def powProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ps => p ^ e * powProd ps

def invProd : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e, _) :: ps => p ^ e * invProd ps

theorem powProd_pos : ∀ {ps : List (ℕ × ℕ)}, (∀ pe ∈ ps, pe.1.Prime) → 0 < powProd ps
  | [], _ => Nat.one_pos
  | (p, e) :: rest, hps => by
    have hp : p.Prime := hps (p, e) (List.mem_cons_self ..)
    have hrest : ∀ pe ∈ rest, pe.1.Prime := fun pe hpe => hps pe (List.mem_cons_of_mem _ hpe)
    exact Nat.mul_pos (pow_pos hp.pos e) (powProd_pos hrest)

theorem fact39_eq : (40 - 1).factorial = 2 ^ 35 * 5 ^ 8 * M := by decide
theorem powProd_psDesc : powProd psDesc = M := by decide
theorem powProd_ps1 : powProd ps1 = M1 := by decide
theorem invProd_ps2 : invProd ps2 = M2 := by decide
theorem coprime_B2_B5 : Nat.Coprime B2 B5 := by decide
theorem bound_gt : M < (lim + 1) * (B * (lim + 1) - 1) := by decide
theorem invB2_mul : (B2 * invB2) % B5 = 1 := by decide
theorem negInvB2_mul : (B2 * negInvB2) % B5 = B5 - 1 := by decide
theorem sub_one_sq_mod : ((B5 - 1) * (B5 - 1)) % B5 = 1 := by decide

theorem psDesc_prime : ∀ pe ∈ psDesc, pe.1.Prime := by
  intro pe hpe
  simp only [psDesc, List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem ps1_prime : ∀ pe ∈ ps1, pe.1.Prime := by
  intro pe hpe
  simp only [ps1, List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl <;> norm_num

theorem ps2_valid : ∀ t ∈ ps2, t.1.Prime ∧ (t.1 * t.2.2) % B5 = 1 := by
  intro t ht
  simp only [ps2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

theorem prime_pow_dvd_or {p e a b : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a b)
    (hd : p ^ e ∣ a * b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
  rcases Nat.dvd_mul.mp hd with ⟨r, s, hra, hsb, hrs⟩
  rcases (Nat.dvd_prime_pow hp).mp ⟨s, hrs.symm⟩ with ⟨i, _, rfl⟩
  rcases (Nat.dvd_prime_pow hp).mp ⟨p ^ i, by rw [mul_comm]; exact hrs.symm⟩ with ⟨j, _, rfl⟩
  by_cases hi : i = 0
  · right
    subst hi
    simpa [← hrs] using hsb
  · by_cases hj : j = 0
    · left
      subst hj
      simpa [← hrs] using hra
    · exfalso
      have hpa : p ∣ a := dvd_trans (dvd_pow_self p hi) hra
      have hpb : p ∣ b := dvd_trans (dvd_pow_self p hj) hsb
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

theorem mod_eq_sub_one_of_add_one_dvd {n K : ℕ} (hK : 1 < K) (h : K ∣ n + 1) :
    n % K = K - 1 := by
  have h1 : (n + 1) % K = 0 := Nat.mod_eq_zero_of_dvd h
  have h2 : n % K < K := Nat.mod_lt n (by omega)
  have h3 : (n % K + 1) % K = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact h1
  by_cases hlt : n % K + 1 < K
  · rw [Nat.mod_eq_of_lt hlt] at h3
    omega
  · omega

-- Part 1: Bounded divisor search for Cases 1 and 2

def checkPow (lim : ℕ) (g : ℕ → Bool) (p : ℕ) : ℕ → ℕ → Bool
  | 0, acc => if acc ≤ lim then g acc else true
  | k + 1, acc =>
    if acc ≤ lim then g acc && checkPow lim g p k (acc * p) else true

def checkBounded (lim : ℕ) (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => if acc ≤ lim then f acc else true
  | (p, e) :: rest, acc => checkPow lim (checkBounded lim f rest) p e acc

def checkCase12 (u : ℕ) : Bool :=
  (M % (B * u + 1) != 0) && (M % (B * u - 1) != 0)

theorem checkPow_sound {lim p : ℕ} {g : ℕ → Bool} (hp : 1 ≤ p) :
    ∀ k acc j, j ≤ k → acc * p ^ j ≤ lim →
      checkPow lim g p k acc = true → g (acc * p ^ j) = true
  | 0, acc, j, hj, hle, h => by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp only [pow_zero, mul_one] at hle ⊢
    simpa [checkPow, hle] using h
  | k + 1, acc, j, hj, hle, h => by
    have hacc : acc ≤ lim :=
      le_trans (Nat.le_mul_of_pos_right acc (pow_pos (by omega) j)) hle
    simp only [checkPow, hacc, ↓reduceIte, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have h1 : acc * p * p ^ j' = acc * p ^ (j' + 1) := by ring
      rw [← h1] at hle ⊢
      exact checkPow_sound hp k (acc * p) j' (Nat.succ_le_succ_iff.mp hj) hle h.2

theorem checkBounded_sound {lim : ℕ} {f : ℕ → Bool} :
    ∀ ps acc u, (∀ pe ∈ ps, pe.1.Prime) → u ∣ powProd ps → acc * u ≤ lim →
      checkBounded lim f ps acc = true → f (acc * u) = true
  | [], acc, u, _, hu, hle, h => by
    have hu1 : u = 1 := Nat.dvd_one.mp hu
    subst hu1
    simp only [mul_one] at hle ⊢
    simpa [checkBounded, hle] using h
  | (p, e) :: rest, acc, u, hps, hu, hle, h => by
    have hp : p.Prime := hps (p, e) (List.mem_cons_self ..)
    have hrest : ∀ pe ∈ rest, pe.1.Prime := fun pe hpe => hps pe (List.mem_cons_of_mem _ hpe)
    rcases Nat.dvd_mul.mp hu with ⟨a, b, ha, hb, rfl⟩
    rcases (Nat.dvd_prime_pow hp).mp ha with ⟨j, hj, rfl⟩
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb (powProd_pos hrest)
    have hle1 : acc * p ^ j ≤ lim :=
      le_trans (Nat.le_mul_of_pos_right _ hbpos) (by simpa [mul_assoc] using hle)
    have hg : checkBounded lim f rest (acc * p ^ j) = true :=
      checkPow_sound hp.one_le e acc j hj hle1 h
    have hle2 : acc * p ^ j * b ≤ lim := by simpa [mul_assoc] using hle
    simpa [mul_assoc] using checkBounded_sound rest (acc * p ^ j) b hrest hb hle2 hg

theorem case12_ok : checkBounded lim checkCase12 psDesc 1 = true := by rfl

-- Part 2: Meet-in-the-middle modulo 5^9 for Cases 3 and 4

def powMods (K p : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, cur, sub => sub.map (fun r => (cur * r) % K)
  | k + 1, cur, sub =>
    sub.map (fun r => (cur * r) % K) ++ powMods K p k ((cur * p) % K) sub

def modDivs (K : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1 % K]
  | (p, e) :: rest => powMods K p e (1 % K) (modDivs K rest)

def invDivs (K init : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => [init % K]
  | (_, e, invp) :: rest => powMods K invp e (1 % K) (invDivs K init rest)

theorem powMods_mem {K p : ℕ} :
    ∀ k cur sub j r, j ≤ k → r ∈ sub →
      (cur * p ^ j * r) % K ∈ powMods K p k cur sub
  | 0, cur, sub, j, r, hj, hr => by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp only [pow_zero, mul_one, powMods]
    exact List.mem_map_of_mem hr
  | k + 1, cur, sub, j, r, hj, hr => by
    cases j with
    | zero =>
      simp only [pow_zero, mul_one, powMods]
      exact List.mem_append_left _ (List.mem_map_of_mem hr)
    | succ j' =>
      simp only [powMods]
      apply List.mem_append_right
      have hih := powMods_mem (K := K) (p := p) k ((cur * p) % K) sub j' r
        (Nat.succ_le_succ_iff.mp hj) hr
      have heq : ((cur * p) % K * p ^ j' * r) % K = (cur * p ^ (j' + 1) * r) % K := by
        calc ((cur * p) % K * p ^ j' * r) % K
            = ((cur * p) % K * (p ^ j' * r)) % K := by rw [mul_assoc]
          _ = (cur * p * (p ^ j' * r)) % K := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (cur * p ^ (j' + 1) * r) % K := by congr 1; ring
      rwa [heq] at hih

theorem mem_modDivs {K : ℕ} :
    ∀ ps u, (∀ pe ∈ ps, pe.1.Prime) → u ∣ powProd ps → u % K ∈ modDivs K ps
  | [], u, _, hu => by
    have hu1 : u = 1 := Nat.dvd_one.mp hu
    subst hu1
    simp [modDivs]
  | (p, e) :: rest, u, hps, hu => by
    have hp : p.Prime := hps (p, e) (List.mem_cons_self ..)
    have hrest : ∀ pe ∈ rest, pe.1.Prime := fun pe hpe => hps pe (List.mem_cons_of_mem _ hpe)
    rcases Nat.dvd_mul.mp hu with ⟨a, b, ha, hb, rfl⟩
    rcases (Nat.dvd_prime_pow hp).mp ha with ⟨j, hj, rfl⟩
    have hrb : b % K ∈ modDivs K rest := mem_modDivs rest b hrest hb
    have hm := powMods_mem (K := K) (p := p) e (1 % K) (modDivs K rest) j (b % K) hj hrb
    have heq : (1 % K * p ^ j * (b % K)) % K = (p ^ j * b) % K := by
      calc (1 % K * p ^ j * (b % K)) % K
          = ((1 % K * p ^ j) % K * (b % K % K)) % K := by rw [Nat.mul_mod]
        _ = ((1 % K % K * (p ^ j % K)) % K * (b % K)) % K := by
            rw [Nat.mod_mod, Nat.mul_mod (1 % K)]
        _ = ((1 * p ^ j) % K * (b % K)) % K := by
            rw [Nat.mod_mod, ← Nat.mul_mod 1]
        _ = (p ^ j * b) % K := by rw [one_mul, ← Nat.mul_mod]
    simpa [modDivs, heq] using hm

theorem pow_inv_mod {K p invp : ℕ} (h : (p * invp) % K = 1) :
    ∀ j, (p ^ j * invp ^ j) % K = 1 % K
  | 0 => by simp
  | j + 1 => by
    have hih := pow_inv_mod h j
    calc (p ^ (j + 1) * invp ^ (j + 1)) % K
        = ((p * invp) * (p ^ j * invp ^ j)) % K := by congr 1; ring
      _ = ((p * invp) % K * ((p ^ j * invp ^ j) % K)) % K := by rw [Nat.mul_mod]
      _ = (1 * (1 % K)) % K := by rw [h, hih]
      _ = 1 % K := by rw [one_mul, Nat.mod_mod]

theorem mem_invDivs {K init : ℕ} (hK : 0 < K) :
    ∀ ps u, (∀ t ∈ ps, t.1.Prime ∧ (t.1 * t.2.2) % K = 1) → u ∣ invProd ps →
      ∃ w ∈ invDivs K init ps, w < K ∧ (u * w) % K = init % K
  | [], u, _, hu => by
    have hu1 : u = 1 := Nat.dvd_one.mp hu
    subst hu1
    exact ⟨init % K, by simp [invDivs], Nat.mod_lt _ hK, by simp⟩
  | (p, e, invp) :: rest, u, hps, hu => by
    have hp : p.Prime := (hps (p, e, invp) (List.mem_cons_self ..)).1
    have hinv : (p * invp) % K = 1 := (hps (p, e, invp) (List.mem_cons_self ..)).2
    have hrest : ∀ t ∈ rest, t.1.Prime ∧ (t.1 * t.2.2) % K = 1 :=
      fun t ht => hps t (List.mem_cons_of_mem _ ht)
    rcases Nat.dvd_mul.mp hu with ⟨a, b, ha, hb, rfl⟩
    rcases (Nat.dvd_prime_pow hp).mp ha with ⟨j, hj, rfl⟩
    rcases mem_invDivs hK rest b hrest hb with ⟨r, hr, _, hbr⟩
    refine ⟨(1 % K * invp ^ j * r) % K, ?_, Nat.mod_lt _ hK, ?_⟩
    · exact powMods_mem e (1 % K) (invDivs K init rest) j r hj hr
    · have hpj : (p ^ j * invp ^ j) % K = 1 % K := pow_inv_mod hinv j
      calc (p ^ j * b * ((1 % K * invp ^ j * r) % K)) % K
          = (p ^ j * b * (1 % K * invp ^ j * r)) % K := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((1 % K) * ((p ^ j * invp ^ j) * (b * r))) % K := by congr 1; ring
        _ = ((1 % K) % K * (((p ^ j * invp ^ j) * (b * r)) % K)) % K := by rw [Nat.mul_mod]
        _ = (1 % K * (((p ^ j * invp ^ j) % K * ((b * r) % K)) % K)) % K := by
            rw [Nat.mod_mod, Nat.mul_mod (p ^ j * invp ^ j)]
        _ = (1 % K * ((1 % K * (init % K)) % K)) % K := by rw [hpj, hbr]
        _ = (1 * (1 * init)) % K := by
            rw [Nat.mul_mod 1, Nat.mul_mod 1 init]
        _ = init % K := by simp

-- Part 3: Purely structural bottom-up merge sort and sorted disjointness checker

def mergeAux (x : ℕ) (xs : List ℕ) (cont : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => x :: xs
  | y :: ys =>
    if Nat.ble x y then x :: cont (y :: ys)
    else y :: mergeAux x xs cont ys

def mergeLists : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => mergeAux x xs (mergeLists xs) ys

theorem mem_mergeAux {x : ℕ} {xs : List ℕ} {cont : List ℕ → List ℕ}
    (hcont : ∀ ys z, z ∈ xs ∨ z ∈ ys → z ∈ cont ys) :
    ∀ ys z, (z = x ∨ z ∈ xs) ∨ z ∈ ys → z ∈ mergeAux x xs cont ys
  | [], z, hz => by
    simp only [mergeAux, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h
  | y :: ys, z, hz => by
    simp only [mergeAux]
    split_ifs
    · rcases hz with (rfl | h) | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hcont (y :: ys) z (Or.inl h))
      · exact List.mem_cons_of_mem _ (hcont (y :: ys) z (Or.inr h))
    · rcases hz with h | h
      · exact List.mem_cons_of_mem _ (mem_mergeAux hcont ys z (Or.inl h))
      · simp only [List.mem_cons] at h
        rcases h with rfl | hys
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_mergeAux hcont ys z (Or.inr hys))

theorem mem_mergeLists : ∀ xs ys z, z ∈ xs ∨ z ∈ ys → z ∈ mergeLists xs ys
  | [], ys, z, hz => by
    simp only [mergeLists, List.not_mem_nil, false_or] at hz ⊢
    exact hz
  | x :: xs, ys, z, hz => by
    simp only [mergeLists]
    apply mem_mergeAux (mem_mergeLists xs) ys z
    simpa [List.mem_cons] using hz

def mergePairs : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeLists a b :: mergePairs rest

theorem mem_mergePairs :
    ∀ ls z, (∃ l ∈ ls, z ∈ l) → ∃ l ∈ mergePairs ls, z ∈ l
  | [], _, ⟨_, hl, _⟩ => by simp at hl
  | [a], z, ⟨l, hl, hz⟩ => by
    simp only [List.mem_singleton] at hl
    subst hl
    exact ⟨l, by simp [mergePairs], hz⟩
  | a :: b :: rest, z, ⟨l, hl, hz⟩ => by
    simp only [List.mem_cons] at hl
    rcases hl with h1 | h2 | hrest
    · rw [h1] at hz
      exact ⟨mergeLists a b, List.mem_cons_self .., mem_mergeLists a b z (Or.inl hz)⟩
    · rw [h2] at hz
      exact ⟨mergeLists a b, List.mem_cons_self .., mem_mergeLists a b z (Or.inr hz)⟩
    · rcases mem_mergePairs rest z ⟨l, hrest, hz⟩ with ⟨l', hl', hz'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hz'⟩

def mergeAll : ℕ → List (List ℕ) → List ℕ
  | 0, ls => ls.flatten
  | fuel + 1, ls =>
    match ls with
    | [] => []
    | [a] => a
    | _ => mergeAll fuel (mergePairs ls)

theorem mem_mergeAll :
    ∀ fuel ls z, (∃ l ∈ ls, z ∈ l) → z ∈ mergeAll fuel ls
  | 0, ls, z, h => List.mem_flatten.mpr h
  | fuel + 1, [], _, ⟨_, hl, _⟩ => by simp at hl
  | fuel + 1, [a], z, ⟨l, hl, hz⟩ => by
    simp only [List.mem_singleton] at hl
    subst hl
    exact hz
  | fuel + 1, a :: b :: rest, z, h =>
    mem_mergeAll fuel (mergePairs (a :: b :: rest)) z (mem_mergePairs (a :: b :: rest) z h)

def msort (l : List ℕ) : List ℕ :=
  mergeAll 11 (l.map fun x => [x])

theorem mem_msort (l : List ℕ) (z : ℕ) (hz : z ∈ l) : z ∈ msort l :=
  mem_mergeAll 11 (l.map fun x => [x]) z
    ⟨[z], List.mem_map_of_mem hz, List.mem_singleton_self z⟩

def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble a b && isSorted (b :: rest)

theorem isSorted_tail : ∀ {a : ℕ} {rest : List ℕ},
    isSorted (a :: rest) = true → isSorted rest = true
  | _, [], _ => rfl
  | _, _ :: _, h => by
    simp only [isSorted, Bool.and_eq_true] at h
    exact h.2

theorem isSorted_le : ∀ {a : ℕ} {rest : List ℕ},
    isSorted (a :: rest) = true → ∀ x ∈ rest, a ≤ x
  | _, [], _, _, hx => by simp at hx
  | a, b :: rest, h, x, hx => by
    simp only [isSorted, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact h.1
    · exact le_trans h.1 (isSorted_le h.2 x hrest)

def disjointAux (a : ℕ) (cont : List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | b :: bs =>
    if Nat.blt a b then cont (b :: bs)
    else if Nat.blt b a then disjointAux a cont bs
    else false

def disjointSorted : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: as, bs => disjointAux a (disjointSorted as) bs

theorem disjointAux_sound {a : ℕ} {as : List ℕ} {cont : List ℕ → Bool}
    (haas : isSorted (a :: as) = true)
    (hcont : ∀ bs, isSorted bs = true → cont bs = true →
      ∀ x ∈ as, ∀ y ∈ bs, x ≠ y) :
    ∀ bs, isSorted bs = true → disjointAux a cont bs = true →
      ∀ x, (x = a ∨ x ∈ as) → ∀ y ∈ bs, x ≠ y
  | [], _, _, _, _, _, hy => by simp at hy
  | b :: bs, hbs, hdisj, x, hx, y, hy => by
    simp only [disjointAux] at hdisj
    split_ifs at hdisj with hab hba
    · rw [Nat.blt_eq] at hab
      rcases hx with rfl | hxas
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hybs
        · omega
        · have hby : b ≤ y := isSorted_le hbs y hybs
          omega
      · exact hcont (b :: bs) hbs hdisj x hxas y hy
    · rw [Nat.blt_eq] at hba
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hybs
      · rcases hx with rfl | hxas
        · omega
        · have hax : a ≤ x := isSorted_le haas x hxas
          omega
      · exact disjointAux_sound haas hcont bs (isSorted_tail hbs) hdisj x hx y hybs

theorem disjointSorted_sound :
    ∀ as bs, isSorted as = true → isSorted bs = true → disjointSorted as bs = true →
      ∀ x ∈ as, ∀ y ∈ bs, x ≠ y
  | [], _, _, _, _, _, hx, _, _ => by simp at hx
  | a :: as, bs, haas, hbs, hdisj, x, hx, y, hy => by
    simp only [disjointSorted] at hdisj
    have hih : ∀ bs', isSorted bs' = true → disjointSorted as bs' = true →
        ∀ x' ∈ as, ∀ y' ∈ bs', x' ≠ y' :=
      fun bs' hbs' hd' x' hx' y' hy' =>
        disjointSorted_sound as bs' (isSorted_tail haas) hbs' hd' x' hx' y' hy'
    exact disjointAux_sound haas hih bs hbs hdisj x (by simpa [List.mem_cons] using hx) y hy

def L1s : List ℕ := msort (modDivs B5 ps1)
def L2plus : List ℕ := msort (invDivs B5 invB2 ps2)
def L2minus : List ℕ := msort (invDivs B5 negInvB2 ps2)

set_option maxRecDepth 10000 in
theorem L1s_sorted : isSorted L1s = true := by rfl
set_option maxRecDepth 10000 in
theorem L2plus_sorted : isSorted L2plus = true := by rfl
set_option maxRecDepth 10000 in
theorem L2minus_sorted : isSorted L2minus = true := by rfl
set_option maxRecDepth 10000 in
theorem L1_L2plus_disj : disjointSorted L1s L2plus = true := by rfl
set_option maxRecDepth 10000 in
theorem L1_L2minus_disj : disjointSorted L1s L2minus = true := by rfl

theorem case4_contra {u : ℕ} (huM : u ∣ M) (hmod : (B2 * u) % B5 = 1) : False := by
  rcases Nat.dvd_mul.mp huM with ⟨u1, u2, hu1, hu2, rfl⟩
  have h1 : u1 % B5 ∈ L1s :=
    mem_msort _ _ (mem_modDivs ps1 u1 ps1_prime (powProd_ps1.symm ▸ hu1))
  rcases mem_invDivs (by decide : 0 < B5) ps2 u2 ps2_valid (invProd_ps2.symm ▸ hu2) with
    ⟨w, hw, hwlt, hu2w⟩
  have h2 : w ∈ L2plus := mem_msort _ _ hw
  have hne : u1 % B5 ≠ w :=
    disjointSorted_sound L1s L2plus L1s_sorted L2plus_sorted L1_L2plus_disj _ h1 _ h2
  have heq : u1 % B5 = w := by
    have hB2w : (B2 * (u2 * w)) % B5 = 1 := by
      calc (B2 * (u2 * w)) % B5
          = (B2 % B5 * ((u2 * w) % B5)) % B5 := by rw [Nat.mul_mod]
        _ = (B2 % B5 * (invB2 % B5)) % B5 := by rw [hu2w]
        _ = (B2 * invB2) % B5 := by rw [← Nat.mul_mod]
        _ = 1 := invB2_mul
    have hL : (u1 * (B2 * (u2 * w))) % B5 = u1 % B5 := by
      calc (u1 * (B2 * (u2 * w))) % B5
          = (u1 % B5 * ((B2 * (u2 * w)) % B5)) % B5 := by rw [Nat.mul_mod]
        _ = (u1 % B5 * 1) % B5 := by rw [hB2w]
        _ = u1 % B5 := by rw [mul_one, Nat.mod_mod]
    have hR : (u1 * (B2 * (u2 * w))) % B5 = w := by
      calc (u1 * (B2 * (u2 * w))) % B5
          = (B2 * (u1 * u2) * w) % B5 := by congr 1; ring
        _ = ((B2 * (u1 * u2)) % B5 * (w % B5)) % B5 := by rw [Nat.mul_mod]
        _ = (1 * (w % B5)) % B5 := by rw [hmod]
        _ = w % B5 := by rw [one_mul, Nat.mod_mod]
        _ = w := Nat.mod_eq_of_lt hwlt
    exact hL.symm.trans hR
  exact hne heq

theorem case3_contra {u : ℕ} (huM : u ∣ M) (hmod : (B2 * u) % B5 = B5 - 1) : False := by
  rcases Nat.dvd_mul.mp huM with ⟨u1, u2, hu1, hu2, rfl⟩
  have h1 : u1 % B5 ∈ L1s :=
    mem_msort _ _ (mem_modDivs ps1 u1 ps1_prime (powProd_ps1.symm ▸ hu1))
  rcases mem_invDivs (by decide : 0 < B5) ps2 u2 ps2_valid (invProd_ps2.symm ▸ hu2) with
    ⟨w, hw, hwlt, hu2w⟩
  have h2 : w ∈ L2minus := mem_msort _ _ hw
  have hne : u1 % B5 ≠ w :=
    disjointSorted_sound L1s L2minus L1s_sorted L2minus_sorted L1_L2minus_disj _ h1 _ h2
  have heq : u1 % B5 = w := by
    have hB2w : (B2 * (u2 * w)) % B5 = B5 - 1 := by
      calc (B2 * (u2 * w)) % B5
          = (B2 % B5 * ((u2 * w) % B5)) % B5 := by rw [Nat.mul_mod]
        _ = (B2 % B5 * (negInvB2 % B5)) % B5 := by rw [hu2w]
        _ = (B2 * negInvB2) % B5 := by rw [← Nat.mul_mod]
        _ = B5 - 1 := negInvB2_mul
    have hL : ((B5 - 1) * (u1 * (B2 * (u2 * w)))) % B5 = u1 % B5 := by
      calc ((B5 - 1) * (u1 * (B2 * (u2 * w)))) % B5
          = ((B5 - 1) % B5 * ((u1 * (B2 * (u2 * w))) % B5)) % B5 := by rw [Nat.mul_mod]
        _ = ((B5 - 1) % B5 * ((u1 % B5 * ((B2 * (u2 * w)) % B5)) % B5)) % B5 := by
            rw [Nat.mul_mod u1]
        _ = ((B5 - 1) % B5 * ((u1 % B5 * (B5 - 1)) % B5)) % B5 := by rw [hB2w]
        _ = ((B5 - 1) * (u1 % B5 * (B5 - 1))) % B5 := by rw [← Nat.mul_mod]
        _ = (((B5 - 1) * (B5 - 1)) * (u1 % B5)) % B5 := by congr 1; ring
        _ = (((B5 - 1) * (B5 - 1)) % B5 * (u1 % B5 % B5)) % B5 := by rw [Nat.mul_mod]
        _ = (1 * (u1 % B5)) % B5 := by rw [sub_one_sq_mod, Nat.mod_mod]
        _ = u1 % B5 := by rw [one_mul, Nat.mod_mod]
    have hR : ((B5 - 1) * (u1 * (B2 * (u2 * w)))) % B5 = w := by
      calc ((B5 - 1) * (u1 * (B2 * (u2 * w)))) % B5
          = ((B5 - 1) * (B2 * (u1 * u2) * w)) % B5 := by congr 1; ring
        _ = ((B5 - 1) % B5 * ((B2 * (u1 * u2) * w) % B5)) % B5 := by rw [Nat.mul_mod]
        _ = ((B5 - 1) % B5 * (((B2 * (u1 * u2)) % B5 * (w % B5)) % B5)) % B5 := by
            rw [Nat.mul_mod (B2 * (u1 * u2))]
        _ = ((B5 - 1) % B5 * (((B5 - 1) * (w % B5)) % B5)) % B5 := by rw [hmod]
        _ = ((B5 - 1) * ((B5 - 1) * (w % B5))) % B5 := by rw [← Nat.mul_mod]
        _ = (((B5 - 1) * (B5 - 1)) * (w % B5)) % B5 := by congr 1; ring
        _ = (((B5 - 1) * (B5 - 1)) % B5 * (w % B5 % B5)) % B5 := by rw [Nat.mul_mod]
        _ = (1 * (w % B5)) % B5 := by rw [sub_one_sq_mod, Nat.mod_mod]
        _ = w % B5 := by rw [one_mul, Nat.mod_mod]
        _ = w := Nat.mod_eq_of_lt hwlt
    exact hL.symm.trans hR
  exact hne heq

end A099119M40R10

theorem OMA.solution :
    OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  open A099119M40R10 in
  intro c x hc hcop hx
  set q := (40 - 1).factorial / c
  have hcq : c * q = 2 ^ 35 * 5 ^ 8 * M := by
    rw [Nat.mul_div_cancel' hc]
    exact fact39_eq
  have hcop25 : Nat.Coprime (2 ^ 35 * 5 ^ 8) q := by
    have h25 : Nat.Coprime 2 q ∧ Nat.Coprime 5 q := by
      have h10 : Nat.Coprime (2 * 5) q := hcop
      exact Nat.coprime_mul_iff_left.mp h10
    exact (h25.1.pow_left 35).mul_left (h25.2.pow_left 8)
  have hdvd_c : 2 ^ 35 * 5 ^ 8 ∣ c :=
    hcop25.dvd_of_dvd_mul_right ⟨M, hcq⟩
  rcases hdvd_c with ⟨d, rfl⟩
  have hdq : d * q = M := by
    have hpos : 0 < 2 ^ 35 * 5 ^ 8 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    linarith
  have hdM : d ∣ M := ⟨q, hdq.symm⟩
  have hMpos : 0 < M := by decide
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hMpos
  have hx_odd : x % 2 = 1 := by
    have hmod2 : x ^ 2 % 2 = 1 := by
      rw [hx]
      omega
    have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · exfalso
      have : x ^ 2 % 2 = 0 := by
        rw [sq, Nat.mul_mod, h0]
      omega
    · exact h1
  set a := x / 2
  have hx_eq : x = 2 * a + 1 := by omega
  have ha_eq : a * (a + 1) = B2 * B5 * d := by
    have h1 : (2 * a + 1) ^ 2 = 4 * 10 * (2 ^ 35 * 5 ^ 8 * d) + 1 := by
      rw [← hx_eq]; exact hx
    have h2 : 4 * (a * (a + 1)) + 1 = 4 * (B2 * B5 * d) + 1 := by
      unfold B2 B5
      linarith
    omega
  have hcop_a : Nat.Coprime a (a + 1) := by
    simp [Nat.coprime_self_add_right]
  have h2 : B2 ∣ a ∨ B2 ∣ a + 1 := by
    apply prime_pow_dvd_or Nat.prime_two hcop_a
    rw [ha_eq]
    exact ⟨B5 * d, by unfold B2; ring⟩
  have h5 : B5 ∣ a ∨ B5 ∣ a + 1 := by
    apply prime_pow_dvd_or (by norm_num) hcop_a
    rw [ha_eq]
    exact ⟨B2 * d, by unfold B5; ring⟩
  have hBpos : 0 < B := by decide
  have hB25 : B = B2 * B5 := rfl
  rcases h2 with h2a | h2a1 <;> rcases h5 with h5a | h5a1
  · -- Case 1: B2 | a and B5 | a
    have hBa : B ∣ a := coprime_B2_B5.mul_dvd_of_dvd_of_dvd h2a h5a
    rcases hBa with ⟨u, hu⟩
    have hud : u * (B * u + 1) = d := by
      apply Nat.eq_of_mul_eq_mul_left hBpos
      calc B * (u * (B * u + 1))
          = (B * u) * (B * u + 1) := by ring
        _ = a * (a + 1) := by rw [← hu]
        _ = B * d := by rw [ha_eq, hB25]
    have huM : u ∣ M := dvd_trans ⟨B * u + 1, hud.symm⟩ hdM
    have hvM : B * u + 1 ∣ M := dvd_trans ⟨u, by rw [mul_comm]; exact hud.symm⟩ hdM
    have hdle : d ≤ M := Nat.le_of_dvd hMpos hdM
    have hule : u ≤ lim := by
      by_contra hgt
      have hge : lim + 1 ≤ u := by omega
      have h1 : B * (lim + 1) - 1 ≤ B * u + 1 := by
        have : B * (lim + 1) ≤ B * u := Nat.mul_le_mul_left B hge
        omega
      have h2 : (lim + 1) * (B * (lim + 1) - 1) ≤ u * (B * u + 1) :=
        Nat.mul_le_mul hge h1
      have h3 := bound_gt
      omega
    have hchk : checkCase12 (1 * u) = true :=
      checkBounded_sound psDesc 1 u psDesc_prime (powProd_psDesc.symm ▸ huM)
        (by simpa using hule) case12_ok
    simp only [one_mul, checkCase12, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    exact hchk.1 (Nat.mod_eq_zero_of_dvd hvM)
  · -- Case 3: B2 | a and B5 | a + 1
    rcases h2a with ⟨u, hu⟩
    rcases h5a1 with ⟨v, hv⟩
    have huvd : u * v = d := by
      apply Nat.eq_of_mul_eq_mul_left hBpos
      calc B * (u * v)
          = (B2 * u) * (B5 * v) := by rw [hB25]; ring
        _ = a * (a + 1) := by rw [← hu, ← hv]
        _ = B * d := by rw [ha_eq, hB25]
    have huM : u ∣ M := dvd_trans ⟨v, huvd.symm⟩ hdM
    have hmod : (B2 * u) % B5 = B5 - 1 :=
      mod_eq_sub_one_of_add_one_dvd (by decide) ⟨v, by rw [← hu]; exact hv⟩
    exact case3_contra huM hmod
  · -- Case 4: B2 | a + 1 and B5 | a
    rcases h2a1 with ⟨u, hu⟩
    rcases h5a with ⟨v, hv⟩
    have huvd : u * v = d := by
      apply Nat.eq_of_mul_eq_mul_left hBpos
      calc B * (u * v)
          = (B5 * v) * (B2 * u) := by rw [hB25]; ring
        _ = a * (a + 1) := by rw [← hu, ← hv]
        _ = B * d := by rw [ha_eq, hB25]
    have huM : u ∣ M := dvd_trans ⟨v, huvd.symm⟩ hdM
    have hmod : (B2 * u) % B5 = 1 := by
      have heq : B2 * u = B5 * v + 1 := by rw [← hu, ← hv]
      rw [heq, Nat.mul_add_mod]
      decide
    exact case4_contra huM hmod
  · -- Case 2: B2 | a + 1 and B5 | a + 1
    have hBa1 : B ∣ a + 1 := coprime_B2_B5.mul_dvd_of_dvd_of_dvd h2a1 h5a1
    rcases hBa1 with ⟨u, hu⟩
    have hupos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      subst hu0
      simp at hu
    have ha_sub : a = B * u - 1 := by omega
    have hud : u * (B * u - 1) = d := by
      apply Nat.eq_of_mul_eq_mul_left hBpos
      calc B * (u * (B * u - 1))
          = (B * u - 1) * (B * u) := by ring
        _ = a * (a + 1) := by rw [← ha_sub, ← hu]
        _ = B * d := by rw [ha_eq, hB25]
    have huM : u ∣ M := dvd_trans ⟨B * u - 1, hud.symm⟩ hdM
    have hvM : B * u - 1 ∣ M := dvd_trans ⟨u, by rw [mul_comm]; exact hud.symm⟩ hdM
    have hdle : d ≤ M := Nat.le_of_dvd hMpos hdM
    have hule : u ≤ lim := by
      by_contra hgt
      have hge : lim + 1 ≤ u := by omega
      have h1 : B * (lim + 1) - 1 ≤ B * u - 1 := by
        have : B * (lim + 1) ≤ B * u := Nat.mul_le_mul_left B hge
        omega
      have h2 : (lim + 1) * (B * (lim + 1) - 1) ≤ u * (B * u - 1) :=
        Nat.mul_le_mul hge h1
      have h3 := bound_gt
      omega
    have hchk : checkCase12 (1 * u) = true :=
      checkBounded_sound psDesc 1 u psDesc_prime (powProd_psDesc.symm ▸ huM)
        (by simpa using hule) case12_ok
    simp only [one_mul, checkCase12, Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
    exact hchk.2 (Nat.mod_eq_zero_of_dvd hvM)
