import OMAStatements.S_oeis_a371113_c2

namespace OMA.P_oeis_a371113_c2

open OMA.S_oeis_a371113_c2

/-! ### Big-endian decimal digit helpers -/

private def padDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | w + 1, n => padDigits w (n / 10) ++ [n % 10]

private def fromBE : List ℕ → ℕ → ℕ
  | [], acc => acc
  | d :: ds, acc => fromBE ds (10 * acc + d)

private lemma padDigits_length (w n : ℕ) : (padDigits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [padDigits, ih]

private lemma padDigits_lt_ten (w n : ℕ) : ∀ d ∈ padDigits w n, d < 10 := by
  induction w generalizing n with
  | zero => simp [padDigits]
  | succ w ih =>
    intro d hd
    simp only [padDigits, List.mem_append, List.mem_singleton] at hd
    rcases hd with h | rfl
    · exact ih (n / 10) d h
    · omega

private lemma fromBE_append (xs ys : List ℕ) (acc : ℕ) :
    fromBE (xs ++ ys) acc = fromBE ys (fromBE xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons d ds ih => exact ih (10 * acc + d)

private lemma fromBE_shift (xs : List ℕ) (acc : ℕ) :
    fromBE xs acc = acc * 10 ^ xs.length + fromBE xs 0 := by
  induction xs generalizing acc with
  | nil => simp [fromBE]
  | cons e es ih =>
    rw [fromBE, fromBE, ih (10 * acc + e), ih (10 * 0 + e)]
    simp only [List.length_cons, pow_succ']
    ring

private lemma fromBE_eq_mod (w n acc : ℕ) :
    fromBE (padDigits w n) acc = acc * 10 ^ w + n % 10 ^ w := by
  induction w generalizing n acc with
  | zero => simp [padDigits, fromBE, Nat.mod_one]
  | succ w ih =>
    rw [padDigits, fromBE_append, ih]
    simp only [fromBE]
    have hpow : 10 ^ (w + 1) = 10 ^ w * 10 := by ring
    have hdiv : n % (10 ^ w * 10) = 10 * ((n / 10) % 10 ^ w) + n % 10 := by
      have h1 : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
      have h2 : n / 10 = 10 ^ w * (n / 10 / 10 ^ w) + (n / 10) % 10 ^ w :=
        (Nat.div_add_mod (n / 10) (10 ^ w)).symm
      have hlt1 : n % 10 < 10 := by omega
      have hlt2 : (n / 10) % 10 ^ w < 10 ^ w := Nat.mod_lt _ (by positivity)
      have hlt : 10 * ((n / 10) % 10 ^ w) + n % 10 < 10 ^ w * 10 := by omega
      calc n % (10 ^ w * 10)
          = ((10 ^ w * 10) * (n / 10 / 10 ^ w) + (10 * ((n / 10) % 10 ^ w) + n % 10)) % (10 ^ w * 10) := by
              congr 1; linarith
        _ = 10 * ((n / 10) % 10 ^ w) + n % 10 := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hpow, hdiv]
    ring

private lemma padDigits_fromBE (xs : List ℕ) (hx : ∀ d ∈ xs, d < 10) :
    padDigits xs.length (fromBE xs 0) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs d ih =>
    have hxs : ∀ e ∈ xs, e < 10 := fun e he => hx e (List.mem_append_left _ he)
    have hd : d < 10 := hx d (by simp)
    rw [List.length_append, List.length_singleton, fromBE_append]
    simp only [fromBE, padDigits]
    have hdiv : (10 * fromBE xs 0 + d) / 10 = fromBE xs 0 := by omega
    have hmod : (10 * fromBE xs 0 + d) % 10 = d := by omega
    rw [hdiv, hmod, ih hxs]

private lemma fromBE_le_lt (xs : List ℕ) (acc : ℕ) (hx : ∀ d ∈ xs, d < 10) :
    acc * 10 ^ xs.length ≤ fromBE xs acc ∧ fromBE xs acc < (acc + 1) * 10 ^ xs.length := by
  induction xs generalizing acc with
  | nil => simp [fromBE]
  | cons d ds ih =>
    have hd : d < 10 := hx d (by simp)
    have hds : ∀ e ∈ ds, e < 10 := fun e he => hx e (by simp [he])
    have ⟨hlo, hhi⟩ := ih (10 * acc + d) hds
    simp only [fromBE, List.length_cons, pow_succ']
    constructor <;> nlinarith

private lemma reverseInto_eq (w n acc : ℕ) :
    reverseInto w n acc = fromBE (padDigits w n).reverse acc := by
  induction w generalizing n acc with
  | zero => rfl
  | succ w ih =>
    simp only [reverseInto, padDigits, List.reverse_append, List.reverse_singleton,
      List.singleton_append, fromBE]
    exact ih (n / 10) (10 * acc + n % 10)

private lemma isPal_iff_reverseInto (w n : ℕ) (hn : n < 10 ^ w) :
    (padDigits w n).reverse = padDigits w n ↔ n = reverseInto w n 0 := by
  constructor
  · intro h
    rw [reverseInto_eq, h, fromBE_eq_mod, zero_mul, zero_add, Nat.mod_eq_of_lt hn]
  · intro h
    rw [reverseInto_eq] at h
    have hlen : (padDigits w n).reverse.length = w := by simp [padDigits_length]
    have hlt : ∀ d ∈ (padDigits w n).reverse, d < 10 := fun d hd =>
      padDigits_lt_ten w n d (List.mem_reverse.mp hd)
    have hp := congrArg (padDigits w) h
    have h1 := padDigits_fromBE (padDigits w n).reverse hlt
    rw [hlen] at h1
    rw [h1] at hp
    exact hp.symm

private lemma padDigits_append (w1 w2 a b : ℕ) (hb : b < 10 ^ w2) :
    padDigits (w1 + w2) (a * 10 ^ w2 + b) = padDigits w1 a ++ padDigits w2 b := by
  induction w2 generalizing b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hb
    subst hb; simp [padDigits]
  | succ w2 ih =>
    rw [← add_assoc, padDigits, padDigits]
    have hdiv : (a * 10 ^ (w2 + 1) + b) / 10 = a * 10 ^ w2 + b / 10 := by
      have : a * 10 ^ (w2 + 1) = 10 * (a * 10 ^ w2) := by ring
      omega
    have hmod : (a * 10 ^ (w2 + 1) + b) % 10 = b % 10 := by
      have : a * 10 ^ (w2 + 1) = 10 * (a * 10 ^ w2) := by ring
      omega
    have hb' : b / 10 < 10 ^ w2 := by
      have : 10 ^ (w2 + 1) = 10 * 10 ^ w2 := by ring
      omega
    rw [hdiv, hmod, ih (b / 10) hb', List.append_assoc]

private lemma padDigits_split (n r : ℕ) (hr : r < 10 ^ (n + 1)) :
    padDigits (n + 1) r = (r / 10 ^ n) :: padDigits n (r % 10 ^ n) := by
  induction n generalizing r with
  | zero =>
    have hr10 : r < 10 := by simpa using hr
    simp [padDigits, Nat.mod_eq_of_lt hr10]
  | succ n ih =>
    rw [padDigits]
    have hr' : r / 10 < 10 ^ (n + 1) := by
      have : 10 ^ (n + 2) = 10 * 10 ^ (n + 1) := by ring
      omega
    rw [ih (r / 10) hr', List.cons_append]
    have hdiv : r / 10 / 10 ^ n = r / 10 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hmod : (r / 10) % 10 ^ n = (r % 10 ^ (n + 1)) / 10 := by
      have hp : 10 ^ (n + 1) = 10 * 10 ^ n := by ring
      rw [hp]
      have h1 := Nat.div_add_mod r 10
      have h2 := Nat.div_add_mod (r / 10) (10 ^ n)
      have hlt : 10 * ((r / 10) % 10 ^ n) + r % 10 < 10 * 10 ^ n := by
        have := Nat.mod_lt (r / 10) (by positivity : 0 < 10 ^ n)
        omega
      have heq : r % (10 * 10 ^ n) = 10 * ((r / 10) % 10 ^ n) + r % 10 := by
        calc r % (10 * 10 ^ n)
            = ((10 * 10 ^ n) * (r / 10 / 10 ^ n) + (10 * ((r / 10) % 10 ^ n) + r % 10)) % (10 * 10 ^ n) := by
                congr 1; linarith
          _ = 10 * ((r / 10) % 10 ^ n) + r % 10 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [heq]; omega
    have hmod10 : r % 10 = (r % 10 ^ (n + 1)) % 10 := by
      have hp : 10 ∣ 10 ^ (n + 1) := dvd_pow_self 10 (by omega)
      exact (Nat.mod_mod_of_dvd r hp).symm
    rw [hdiv, hmod, hmod10]
    rfl

private lemma fromBE_digits_rev (l : List ℕ) :
    fromBE l.reverse 0 = Nat.ofDigits 10 l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.reverse_cons, fromBE_append, fromBE, Nat.ofDigits_cons]
    rw [ih]
    ring

private lemma decDigits_lt_ten (n : ℕ) : ∀ d ∈ decDigits n, d < 10 := by
  unfold decDigits
  split_ifs with h
  · simp
  · intro d hd
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

private lemma decDigits_fromBE (n : ℕ) : fromBE (decDigits n) 0 = n := by
  unfold decDigits
  split_ifs with h
  · subst h; rfl
  · rw [fromBE_digits_rev, Nat.ofDigits_digits]

private lemma decDigits_head_ne_zero (n : ℕ) (hn : 0 < n) :
    ∀ d ds, decDigits n = d :: ds → d ≠ 0 := by
  intro d ds h
  unfold decDigits at h
  rw [if_neg hn.ne'] at h
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast := Nat.getLast_digit_ne_zero 10 hn.ne'
  have hrev : (Nat.digits 10 n).reverse.head? = (Nat.digits 10 n).getLast? := List.head?_reverse
  rw [h, List.getLast?_eq_getLast_of_ne_nil hne] at hrev
  exact (Option.some.inj hrev) ▸ hlast

private lemma decDigits_ofDigits_rev (ds : List ℕ) (hlt : ∀ d ∈ ds, d < 10)
    (hne : ds ≠ []) (hhead : ∀ d rest, ds = d :: rest → d ≠ 0) :
    decDigits (fromBE ds 0) = ds := by
  have hlast : ds.reverse.getLast (List.reverse_ne_nil_iff.mpr hne) ≠ 0 := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d rest =>
      simp only [List.reverse_cons, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simpa using hhead d rest rfl
  have hpos : fromBE ds 0 ≠ 0 := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d rest =>
      have hd0 : 1 ≤ d := Nat.pos_of_ne_zero (hhead d rest rfl)
      have hrest : ∀ e ∈ rest, e < 10 := fun e he => hlt e (by simp [he])
      have hlo := (fromBE_le_lt rest (10 * 0 + d) hrest).1
      have hpow : 1 ≤ 10 ^ rest.length := Nat.one_le_pow _ _ (by norm_num)
      have hmul : 1 ≤ (10 * 0 + d) * 10 ^ rest.length := Nat.mul_pos (by omega) hpow
      change fromBE rest (10 * 0 + d) ≠ 0
      omega
  unfold decDigits
  rw [if_neg hpos]
  have hdig : Nat.digits 10 (fromBE ds 0) = ds.reverse := by
    rw [show fromBE ds 0 = Nat.ofDigits 10 ds.reverse by
      simpa using fromBE_digits_rev ds.reverse]
    exact Nat.digits_ofDigits 10 (by norm_num) ds.reverse
      (fun l hl => hlt l (List.mem_reverse.mp hl)) (fun _ => hlast)
  rw [hdig, List.reverse_reverse]

private lemma countDigits_eq (fuel n : ℕ) (hf : n ≤ fuel) :
    countDigits fuel n = (decDigits n).length := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    unfold countDigits
    by_cases h10 : n < 10
    · rw [if_pos h10]
      unfold decDigits
      split_ifs with h0
      · rfl
      · rw [List.length_reverse, Nat.digits_of_lt 10 n h0 h10]; rfl
    · rw [if_neg h10]
      have hne0 : n ≠ 0 := by omega
      have hdiv_pos : 0 < n / 10 := by omega
      rw [ih (n / 10) (by omega)]
      unfold decDigits
      rw [if_neg hne0, if_neg hdiv_pos.ne', List.length_reverse, List.length_reverse]
      have hd := Nat.digits_def' (b := 10) (n := n) (by norm_num) (by omega)
      rw [hd]
      rfl

private lemma width_eq (n : ℕ) : width n = (decDigits n).length :=
  countDigits_eq n n le_rfl

private lemma width_pos (n : ℕ) : 1 ≤ width n := by
  rw [width_eq]; unfold decDigits
  split_ifs with h
  · simp
  · rw [List.length_reverse]
    exact List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr h)

private lemma padDigits_width (n : ℕ) : padDigits (width n) n = decDigits n := by
  have h := padDigits_fromBE (decDigits n) (decDigits_lt_ten n)
  rw [decDigits_fromBE n] at h
  rw [width_eq]
  exact h

private lemma lt_pow_width (n : ℕ) : n < 10 ^ width n := by
  have h := (fromBE_le_lt (decDigits n) 0 (decDigits_lt_ten n)).2
  simp only [decDigits_fromBE, zero_add, one_mul] at h
  rw [width_eq]
  exact h

private lemma pow_width_sub_one_le (n : ℕ) (hn : 0 < n) : 10 ^ (width n - 1) ≤ n := by
  rw [width_eq]
  cases h : decDigits n with
  | nil =>
    have := decDigits_fromBE n
    rw [h] at this; dsimp [fromBE] at this; omega
  | cons d ds =>
    have hd0 : 1 ≤ d := Nat.pos_of_ne_zero (decDigits_head_ne_zero n hn d ds h)
    have hds : ∀ e ∈ ds, e < 10 := fun e he => decDigits_lt_ten n e (by rw [h]; simp [he])
    have hlo := (fromBE_le_lt ds (10 * 0 + d) hds).1
    have heq : n = fromBE ds (10 * 0 + d) := by
      have := decDigits_fromBE n; rw [h] at this; exact this.symm
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hpow : 10 ^ ds.length ≤ (10 * 0 + d) * 10 ^ ds.length := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma width_eq_iff (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) :
    width n = k ↔ 10 ^ (k - 1) ≤ n ∧ n < 10 ^ k := by
  constructor
  · rintro rfl; exact ⟨pow_width_sub_one_le n hn, lt_pow_width n⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : width n ≤ k - 1 := by omega
      have h2 : 10 ^ width n ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) h1
      have := lt_pow_width n; omega
    · have h1 : k ≤ width n - 1 := by omega
      have h2 : 10 ^ k ≤ 10 ^ (width n - 1) := Nat.pow_le_pow_right (by norm_num) h1
      have := pow_width_sub_one_le n hn; omega

private lemma width_mono {a b : ℕ} (h : a ≤ b) : width a ≤ width b := by
  by_cases ha : a = 0
  · subst ha; simpa [width, countDigits] using width_pos b
  · by_contra hgt; push Not at hgt
    have h1 : 10 ^ width b ≤ 10 ^ (width a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := pow_width_sub_one_le a (by omega)
    have := lt_pow_width b
    omega

private lemma decDigits_eq_pad_of_bounds (k n : ℕ) (hk : 1 ≤ k)
    (hlo : 10 ^ (k - 1) ≤ n) (hhi : n < 10 ^ k) :
    decDigits n = padDigits k n := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hlo
  have hw : width n = k := (width_eq_iff n k hn hk).mpr ⟨hlo, hhi⟩
  rw [← hw, padDigits_width]

private lemma isTriplePal_iff_reverseInto (a b c : ℕ) :
    IsTriplePal a b c ↔
      let p := a * 10 ^ width b + b
      let w := width a + width b
      let v := p * 10 ^ width c + c
      v = reverseInto (w + width c) v 0 := by
  dsimp only
  set p := a * 10 ^ width b + b
  set w := width a + width b
  set v := p * 10 ^ width c + c
  unfold IsTriplePal
  have hpd_p : padDigits w p = decDigits a ++ decDigits b := by
    rw [padDigits_append (width a) (width b) a b (lt_pow_width b), padDigits_width, padDigits_width]
  have hp_lt : p < 10 ^ w := by
    have ha := lt_pow_width a
    have hb := lt_pow_width b
    have : 10 ^ w = 10 ^ width a * 10 ^ width b := pow_add 10 _ _
    dsimp [p]; nlinarith
  have hpd_v : padDigits (w + width c) v = decDigits a ++ decDigits b ++ decDigits c := by
    rw [padDigits_append w (width c) p c (lt_pow_width c), hpd_p, padDigits_width]
  have hv_lt : v < 10 ^ (w + width c) := by
    have hc := lt_pow_width c
    have : 10 ^ (w + width c) = 10 ^ w * 10 ^ width c := pow_add 10 _ _
    dsimp [v]; nlinarith
  rw [← hpd_v]
  exact isPal_iff_reverseInto (w + width c) v hv_lt

/-! ### Exact specifications of `shortThird`, `scan`, `addThird`, and `next` -/

private lemma shortThird_spec (b used limit : ℕ) (P : ℕ → Prop)
    (hP : ∀ x, x ≤ limit → (used.testBit x = false ↔ P x))
    (p w : ℕ) :
    ∀ (n rem place suffix power : ℕ) (pref : List ℕ),
      n + pref.length = w →
      rem < 10 ^ n →
      (0 < n → place = 10 ^ (n - 1)) →
      power = 10 ^ pref.length →
      suffix = fromBE pref.reverse 0 →
      padDigits w p = pref ++ padDigits n rem →
      (∀ d ∈ pref, d < 10) →
      match shortThird b used limit n rem place suffix power with
      | some c =>
          b < c ∧ c ≤ limit ∧ P c ∧
          pref.length < width c ∧ width c ≤ w ∧
          (padDigits w p ++ decDigits c).reverse = padDigits w p ++ decDigits c ∧
          ∀ c', b < c' → c' ≤ limit → P c' →
            pref.length < width c' → width c' ≤ w →
            (padDigits w p ++ decDigits c').reverse = padDigits w p ++ decDigits c' →
            c ≤ c'
      | none =>
          ∀ c', b < c' → c' ≤ limit → P c' →
            pref.length < width c' → width c' ≤ w →
            (padDigits w p ++ decDigits c').reverse ≠ padDigits w p ++ decDigits c'
  | 0, _, _, _, _, pref, hlen, _, _, _, _, _, _ => by
    simp only [shortThird]
    intro c' _ _ _ h1 h2; omega
  | n + 1, rem, place, suffix, power, pref, hlen, hrem, hpl, hpow, hsuf, hpd, hd => by
    simp only [shortThird]
    have hpl' : place = 10 ^ n := by simpa using hpl (by omega)
    have hsplit : padDigits (n + 1) rem = (rem / 10 ^ n) :: padDigits n (rem % 10 ^ n) :=
      padDigits_split n rem hrem
    set d := rem / 10 ^ n
    set r := rem % 10 ^ n
    set c := d * 10 ^ pref.length + suffix
    have hd_lt : d < 10 := by
      have : rem < 10 ^ n * 10 := by simpa [pow_succ] using hrem
      exact Nat.div_lt_of_lt_mul this
    have hr_lt : r < 10 ^ n := Nat.mod_lt _ (by positivity)
    have hpd' : padDigits w p = (pref ++ [d]) ++ padDigits n r := by
      rw [hpd, hsplit, List.append_assoc, List.singleton_append]
    have hrev_pref : ∀ e ∈ pref.reverse, e < 10 := fun e he => hd e (List.mem_reverse.mp he)
    have hsuf_lt : suffix < 10 ^ pref.length := by
      rw [hsuf]
      have hlen_r : pref.reverse.length = pref.length := List.length_reverse
      simpa [hlen_r] using (fromBE_le_lt pref.reverse 0 hrev_pref).2
    have hc_lt : c < 10 ^ (pref.length + 1) := by
      have : 10 ^ (pref.length + 1) = 10 * 10 ^ pref.length := by ring
      dsimp [c]; nlinarith
    have hc_eq_fromBE : fromBE (d :: pref.reverse) 0 = c := by
      simp only [fromBE, fromBE_shift pref.reverse (10 * 0 + d), List.length_reverse, ← hsuf]
      dsimp [c]; ring
    have hpal_at_len : ∀ c', width c' = pref.length + 1 →
        (padDigits w p ++ decDigits c').reverse = padDigits w p ++ decDigits c' →
        c' = c ∧ (padDigits n r).reverse = padDigits n r := by
      intro c' hwc' hpal'
      have hlen_c' : (decDigits c').length = pref.length + 1 := by rwa [← width_eq]
      have hrev_eq : (pref ++ [d]) ++ padDigits n r ++ decDigits c' =
          (decDigits c').reverse ++ (padDigits n r).reverse ++ (d :: pref.reverse) := by
        simpa [hpd', List.append_assoc, List.reverse_append] using hpal'.symm
      have htake_l : ((pref ++ [d]) ++ padDigits n r ++ decDigits c').take (pref.length + 1) =
          pref ++ [d] := by
        rw [List.append_assoc, List.take_append_of_le_length (by simp)]; simp
      have htake_r : ((decDigits c').reverse ++ (padDigits n r).reverse ++ (d :: pref.reverse)).take
          (pref.length + 1) = (decDigits c').reverse := by
        rw [List.append_assoc, List.take_append_of_le_length (by simp [hlen_c'])]; simp [hlen_c']
      have hc_dig : decDigits c' = d :: pref.reverse := by
        have ht := congrArg (List.take (pref.length + 1)) hrev_eq
        rw [htake_l, htake_r] at ht
        simpa [List.reverse_reverse, List.reverse_append] using congrArg List.reverse ht.symm
      have hc_val : c' = c := by
        rw [← decDigits_fromBE c', hc_dig, hc_eq_fromBE]
      have hmid : (padDigits n r).reverse = padDigits n r := by
        rw [hc_dig, List.reverse_cons, List.reverse_reverse] at hrev_eq
        exact Eq.symm (by simpa [List.append_assoc] using hrev_eq)
      exact ⟨hc_val, hmid⟩
    have hc_pal_iff : d ≠ 0 →
        ((padDigits w p ++ decDigits c).reverse = padDigits w p ++ decDigits c ↔
          r = reverseInto n r 0) := by
      intro hd0
      have hc_lo : 10 ^ pref.length ≤ c := by
        have := Nat.le_mul_of_pos_left (10 ^ pref.length) (Nat.pos_of_ne_zero hd0)
        dsimp [c]; omega
      have hcdig : decDigits c = d :: pref.reverse := by
        rw [← hc_eq_fromBE]
        exact decDigits_ofDigits_rev (d :: pref.reverse)
          (fun e he => by simp only [List.mem_cons] at he; rcases he with rfl | h; exact hd_lt; exact hrev_pref e h)
          (List.cons_ne_nil _ _) (fun _ _ he => by cases he; exact hd0)
      rw [hpd', hcdig, ← isPal_iff_reverseInto n r hr_lt]
      constructor
      · intro h
        have h1 : (pref ++ [d]) ++ padDigits n r ++ (d :: pref.reverse) =
            (pref ++ [d]) ++ (padDigits n r).reverse ++ (d :: pref.reverse) := by
          simpa [List.append_assoc, List.reverse_append] using h.symm
        exact Eq.symm (by simpa [List.append_assoc] using h1)
      · intro h
        simp [List.append_assoc, List.reverse_append, h]
    have hd_val : rem / place = d := by rw [hpl']
    have hr_val : rem % place = r := by rw [hpl']
    have hc_val : rem / place * power + suffix = c := by rw [hpl', hpow]
    by_cases hhit : d ≠ 0 ∧ b < c ∧ c ≤ limit ∧ P c ∧ r = reverseInto n r 0
    · have hif : (rem / place != 0 && decide (b < rem / place * power + suffix) &&
          decide (rem / place * power + suffix ≤ limit) &&
          !used.testBit (rem / place * power + suffix) &&
          (rem % place == reverseInto n (rem % place) 0)) = true := by
        rw [hc_val, hd_val, hr_val]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
          Bool.not_eq_true', beq_iff_eq]
        exact ⟨⟨⟨⟨hhit.1, hhit.2.1⟩, hhit.2.2.1⟩, (hP c hhit.2.2.1).mpr hhit.2.2.2.1⟩, hhit.2.2.2.2⟩
      rw [if_pos hif, hc_val]
      have hwc : width c = pref.length + 1 := by
        have hc_lo : 10 ^ pref.length ≤ c := by
          have := Nat.le_mul_of_pos_left (10 ^ pref.length) (Nat.pos_of_ne_zero hhit.1)
          dsimp [c]; omega
        exact (width_eq_iff c (pref.length + 1) (lt_of_lt_of_le (by positivity) hc_lo) (by omega)).mpr
          ⟨by simpa using hc_lo, hc_lt⟩
      refine ⟨hhit.2.1, hhit.2.2.1, hhit.2.2.2.1, by omega, by omega,
        (hc_pal_iff hhit.1).mpr hhit.2.2.2.2, ?_⟩
      intro c' hbc' _ _ hlo' _ hpal'
      by_cases heq : width c' = pref.length + 1
      · exact (hpal_at_len c' heq hpal').1.symm.le
      · have hgt : pref.length + 1 < width c' := by omega
        have h1 : 10 ^ (pref.length + 1) ≤ 10 ^ (width c' - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := pow_width_sub_one_le c' (by omega)
        omega
    · have hif : ¬ (rem / place != 0 && decide (b < rem / place * power + suffix) &&
          decide (rem / place * power + suffix ≤ limit) &&
          !used.testBit (rem / place * power + suffix) &&
          (rem % place == reverseInto n (rem % place) 0)) = true := by
        rw [hc_val, hd_val, hr_val]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
          Bool.not_eq_true', beq_iff_eq]
        rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        exact hhit ⟨h1, h2, h3, (hP c h3).mp h4, h5⟩
      rw [if_neg hif, hr_val, hc_val]
      have hpl_div : 0 < n → place / 10 = 10 ^ (n - 1) := by
        intro hn; rw [hpl']
        cases n with
        | zero => omega
        | succ m => rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
      have hpow' : 10 * power = 10 ^ (pref ++ [d]).length := by
        rw [hpow, List.length_append, List.length_singleton, pow_succ']
      have hsuf' : c = fromBE (pref ++ [d]).reverse 0 := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hc_eq_fromBE]
      have hd' : ∀ e ∈ pref ++ [d], e < 10 := fun e he => by
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with h | rfl
        · exact hd e h
        · exact hd_lt
      have hih := shortThird_spec b used limit P hP p w n r (place / 10) c (10 * power) (pref ++ [d])
        (by simp; omega) hr_lt hpl_div hpow' hsuf' hpd' hd'
      have hno_at : ∀ c', b < c' → c' ≤ limit → P c' → width c' = pref.length + 1 →
          (padDigits w p ++ decDigits c').reverse ≠ padDigits w p ++ decDigits c' := by
        intro c' hbc' hcl' hPc' hwc' hpal'
        obtain ⟨hce, hmid⟩ := hpal_at_len c' hwc' hpal'
        have hd0 : d ≠ 0 := by
          have hc_lo : 10 ^ pref.length ≤ c := by
            rw [← hce]
            simpa [hwc'] using pow_width_sub_one_le c' (by omega)
          intro hz; dsimp [c] at hc_lo; rw [hz, zero_mul, zero_add] at hc_lo; omega
        have hr_rev : r = reverseInto n r 0 := (isPal_iff_reverseInto n r hr_lt).mp hmid
        rw [hce] at hbc' hcl' hPc'
        exact hhit ⟨hd0, hbc', hcl', hPc', hr_rev⟩
      cases hs : shortThird b used limit n r (place / 10) c (10 * power) with
      | none =>
        rw [hs] at hih
        intro c' hbc' hcl' hPc' hlo' hhi'
        by_cases heq : width c' = pref.length + 1
        · exact hno_at c' hbc' hcl' hPc' heq
        · exact hih c' hbc' hcl' hPc' (by simp; omega) hhi'
      | some z =>
        rw [hs] at hih
        refine ⟨hih.1, hih.2.1, hih.2.2.1, by simp at hih; omega, hih.2.2.2.2.1, hih.2.2.2.2.2.1, ?_⟩
        intro c' hbc' hcl' hPc' hlo' hhi' hpal'
        by_cases heq : width c' = pref.length + 1
        · exact absurd hpal' (hno_at c' hbc' hcl' hPc' heq)
        · exact hih.2.2.2.2.2.2 c' hbc' hcl' hPc' (by simp; omega) hhi' hpal'

private lemma scan_spec (p w used : ℕ) (hp : p < 10 ^ w) :
    ∀ (fuel start : ℕ),
      match scan p w used start fuel with
      | some c =>
          start ≤ c ∧ c < start + fuel ∧ used.testBit c = false ∧
          (padDigits w p ++ decDigits c).reverse = padDigits w p ++ decDigits c ∧
          ∀ c', start ≤ c' → c' < c →
            used.testBit c' = true ∨
            (padDigits w p ++ decDigits c').reverse ≠ padDigits w p ++ decDigits c'
      | none =>
          ∀ c', start ≤ c' → c' < start + fuel →
            used.testBit c' = true ∨
            (padDigits w p ++ decDigits c').reverse ≠ padDigits w p ++ decDigits c'
  | 0, start => by simp only [scan]; intro c' h1 h2; omega
  | fuel + 1, start => by
    simp only [scan]
    have hv_lt : p * 10 ^ width start + start < 10 ^ (w + width start) := by
      have hc := lt_pow_width start
      have : 10 ^ (w + width start) = 10 ^ w * 10 ^ width start := pow_add 10 _ _
      nlinarith
    have hpd_v : padDigits (w + width start) (p * 10 ^ width start + start) =
        padDigits w p ++ decDigits start := by
      rw [padDigits_append w (width start) p start (lt_pow_width start), padDigits_width]
    have hpal_eq : (p * 10 ^ width start + start ==
        reverseInto (w + width start) (p * 10 ^ width start + start) 0) = true ↔
        (padDigits w p ++ decDigits start).reverse = padDigits w p ++ decDigits start := by
      rw [beq_iff_eq, ← isPal_iff_reverseInto _ _ hv_lt, hpd_v]
    by_cases hhit : (!used.testBit start &&
        (p * 10 ^ width start + start ==
          reverseInto (w + width start) (p * 10 ^ width start + start) 0)) = true
    · rw [if_pos hhit]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhit
      exact ⟨le_rfl, by omega, hhit.1, hpal_eq.mp hhit.2, fun c' h1 h2 => by omega⟩
    · rw [if_neg hhit]
      have hfail : used.testBit start = true ∨
          (padDigits w p ++ decDigits start).reverse ≠ padDigits w p ++ decDigits start := by
        by_cases hb : used.testBit start = true
        · exact Or.inl hb
        · right; intro hpal
          apply hhit
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff.mpr hb, true_and]
          exact hpal_eq.mpr hpal
      have hih := scan_spec p w used hp fuel (start + 1)
      cases hs : scan p w used (start + 1) fuel with
      | none =>
        rw [hs] at hih
        intro c' h1 h2
        by_cases heq : c' = start
        · subst heq; exact hfail
        · exact hih c' (by omega) (by omega)
      | some c =>
        rw [hs] at hih
        refine ⟨by omega, by omega, hih.2.2.1, hih.2.2.2.1, ?_⟩
        intro c' h1 h2
        by_cases heq : c' = start
        · subst heq; exact hfail
        · exact hih.2.2.2.2 c' (by omega) h2

private lemma long_pal_ge (p w c : ℕ) (hw_pos : 1 ≤ w) (hp : p < 10 ^ w) (hw : w < width c)
    (hpal : (padDigits w p ++ decDigits c).reverse = padDigits w p ++ decDigits c) :
    reverseInto w p 0 + 10 ^ w ≤ c := by
  set k := width c
  have hlen_c : (decDigits c).length = k := (width_eq c).symm
  have hlen_p : (padDigits w p).length = w := padDigits_length w p
  have hrev_eq : padDigits w p ++ decDigits c = (decDigits c).reverse ++ (padDigits w p).reverse := by
    simpa [List.reverse_append] using hpal.symm
  have hdrop : (decDigits c).drop (k - w) = (padDigits w p).reverse := by
    have ht := congrArg (List.drop (k - w + w)) hrev_eq
    have h1 : (padDigits w p ++ decDigits c).drop (k - w + w) = (decDigits c).drop (k - w) := by
      rw [add_comm, ← List.drop_drop, List.drop_left' hlen_p]
    have h2 : ((decDigits c).reverse ++ (padDigits w p).reverse).drop (k - w + w) =
        (padDigits w p).reverse := by
      rw [show k - w + w = k by omega, List.drop_left' (by simp [hlen_c])]
    rw [h1, h2] at ht; exact ht
  have hsplit : decDigits c = (decDigits c).take (k - w) ++ (padDigits w p).reverse := by
    rw [← hdrop, List.take_append_drop]
  have htop_ne : (decDigits c).take (k - w) ≠ [] := by
    intro he
    have := congrArg List.length he
    simp [hlen_c] at this; omega
  have htop_ge1 : 1 ≤ fromBE ((decDigits c).take (k - w)) 0 := by
    cases ht : (decDigits c).take (k - w) with
    | nil => exact absurd ht htop_ne
    | cons d rest =>
      have hhead : decDigits c = d :: (rest ++ (padDigits w p).reverse) := by
        rw [hsplit, ht, List.cons_append]
      have hd0 : 1 ≤ d := Nat.pos_of_ne_zero (decDigits_head_ne_zero c (by
        by_contra h0; push Not at h0; have hc0 : c = 0 := by omega
        have hwk : k = 1 := by rw [show k = width c from rfl, hc0]; rfl
        omega) d _ hhead)
      have hrest : ∀ e ∈ rest, e < 10 := fun e he =>
        decDigits_lt_ten c e (by rw [hhead]; simp [he])
      have hlo := (fromBE_le_lt rest (10 * 0 + d) hrest).1
      have hpow : 1 ≤ 10 ^ rest.length := Nat.one_le_pow _ _ (by norm_num)
      have hmul : 1 ≤ (10 * 0 + d) * 10 ^ rest.length := Nat.mul_pos (by omega) hpow
      change 1 ≤ fromBE rest (10 * 0 + d)
      omega
  have hc_eq : c = fromBE ((decDigits c).take (k - w)) 0 * 10 ^ w + reverseInto w p 0 := by
    calc c = fromBE (decDigits c) 0 := (decDigits_fromBE c).symm
      _ = fromBE ((decDigits c).take (k - w) ++ (padDigits w p).reverse) 0 := congrArg (fun l => fromBE l 0) hsplit
      _ = fromBE (padDigits w p).reverse (fromBE ((decDigits c).take (k - w)) 0) := fromBE_append _ _ _
      _ = fromBE ((decDigits c).take (k - w)) 0 * 10 ^ (padDigits w p).reverse.length +
            fromBE (padDigits w p).reverse 0 := fromBE_shift _ _
      _ = fromBE ((decDigits c).take (k - w)) 0 * 10 ^ w + reverseInto w p 0 := by
            rw [List.length_reverse, hlen_p, reverseInto_eq]
  nlinarith

private lemma testBit_or_shift (used z x : ℕ) :
    (used ||| (1 <<< z)).testBit x = (used.testBit x || decide (x = z)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : z = x <;> simp [h, eq_comm]

private lemma addThird_spec' (limit used a b a3 : ℕ) (Q : ℕ → Prop)
    (hQ : ∀ x, x ≤ limit → (used.testBit x = true ↔ Q x))
    (ha3_gt : b < a3)
    (ha3_notQ : a3 ≤ limit → ¬ Q a3)
    (ha3_pal : IsTriplePal a b a3)
    (ha3_min : ∀ c, c < a3 → c ≤ b ∨ Q c ∨ ¬ IsTriplePal a b c) :
    ∀ x, (addThird limit used a b).testBit x = true ↔
      used.testBit x = true ∨ (x ≤ limit ∧ x = a3) := by
  set p := a * 10 ^ width b + b
  set w := width a + width b
  have hpd_p : padDigits w p = decDigits a ++ decDigits b := by
    rw [padDigits_append (width a) (width b) a b (lt_pow_width b), padDigits_width, padDigits_width]
  have hp_lt : p < 10 ^ w := by
    have ha := lt_pow_width a; have hb := lt_pow_width b
    have : 10 ^ w = 10 ^ width a * 10 ^ width b := pow_add 10 _ _
    dsimp [p]; nlinarith
  have hpal_eq : ∀ c, IsTriplePal a b c ↔
      (padDigits w p ++ decDigits c).reverse = padDigits w p ++ decDigits c := fun c => by
    unfold IsTriplePal; rw [hpd_p]
  have hP : ∀ x, x ≤ limit → (used.testBit x = false ↔ ¬ Q x) := fun x hx => by
    rw [Bool.eq_false_iff]; exact not_congr (hQ x hx)
  have hw_pos : 1 ≤ w := by have := width_pos a; omega
  have hshort := shortThird_spec b used limit (fun x => ¬ Q x) hP p w w p (10 ^ (w - 1)) 0 1 []
    (by simp) hp_lt (fun _ => rfl) (by simp) rfl (by simp) (by simp)
  unfold addThird
  change ∀ x, (match shortThird b used limit w p (10 ^ (w - 1)) 0 1 with
    | some c => used ||| (1 <<< c)
    | none =>
      let c := reverseInto w p 0 + 10 ^ w
      if c > limit then used
      else match scan p w used (max c (b + 1)) (limit + 1 - max c (b + 1)) with
        | some z => used ||| (1 <<< z)
        | none => used).testBit x = true ↔ _
  cases hs : shortThird b used limit w p (10 ^ (w - 1)) 0 1 with
  | some c =>
    rw [hs] at hshort
    obtain ⟨hbc, hcl, hnQc, _, hwc_le, hpalc, hminc⟩ := hshort
    have hca3 : c = a3 := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hwa3 : width a3 ≤ w := le_trans (width_mono hgt.le) hwc_le
        have hle := le_trans hgt.le hcl
        exact absurd (hminc a3 ha3_gt hle (ha3_notQ hle) (by simp; exact width_pos a3) hwa3
          ((hpal_eq a3).mp ha3_pal)) (by omega)
      · by_contra hgt; push Not at hgt
        rcases ha3_min c hgt with h | h | h
        · omega
        · exact hnQc h
        · exact h ((hpal_eq c).mpr hpalc)
    subst hca3
    intro x
    rw [testBit_or_shift, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.elim Or.inl fun he => Or.inr ⟨he ▸ hcl, he⟩,
      fun h => h.elim Or.inl fun ⟨_, he⟩ => Or.inr he⟩
  | none =>
    rw [hs] at hshort
    have hno_short : ∀ c', b < c' → c' ≤ limit → ¬ Q c' → width c' ≤ w → ¬ IsTriplePal a b c' :=
      fun c' h1 h2 h3 h4 hp => hshort c' h1 h2 h3 (by simp; exact width_pos c') h4 ((hpal_eq c').mp hp)
    set c0 := reverseInto w p 0 + 10 ^ w
    by_cases hc0 : c0 > limit
    · rw [if_pos hc0]
      have ha3_big : limit < a3 := by
        by_contra hle; push Not at hle
        by_cases hw_le : width a3 ≤ w
        · exact hno_short a3 ha3_gt hle (ha3_notQ hle) hw_le ha3_pal
        · have hge := long_pal_ge p w a3 hw_pos hp_lt (by omega) ((hpal_eq a3).mp ha3_pal)
          omega
      intro x
      exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, h2⟩ => by omega⟩
    · rw [if_neg hc0]
      set st := max c0 (b + 1)
      have hsc := scan_spec p w used hp_lt (limit + 1 - st) st
      cases hsc_eq : scan p w used st (limit + 1 - st) with
      | some z =>
        rw [hsc_eq] at hsc
        obtain ⟨hst_z, hz_lt, hz_free, hz_pal, hz_min⟩ := hsc
        have hz_le : z ≤ limit := by omega
        have hza3 : z = a3 := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            have ha3_le : a3 ≤ limit := le_trans hgt.le hz_le
            have ha3_ge_st : st ≤ a3 := by
              have hw_gt : w < width a3 := by
                by_contra hle; push Not at hle
                exact hno_short a3 ha3_gt ha3_le (ha3_notQ ha3_le) hle ha3_pal
              exact max_le (long_pal_ge p w a3 hw_pos hp_lt hw_gt ((hpal_eq a3).mp ha3_pal)) (by omega)
            rcases hz_min a3 ha3_ge_st hgt with h | h
            · exact absurd ((hQ a3 ha3_le).mp h) (ha3_notQ ha3_le)
            · exact h ((hpal_eq a3).mp ha3_pal)
          · by_contra hgt; push Not at hgt
            rcases ha3_min z hgt with h | h | h
            · omega
            · exact absurd ((hQ z hz_le).mpr h) (by simp [hz_free])
            · exact h ((hpal_eq z).mpr hz_pal)
        subst hza3
        intro x
        rw [testBit_or_shift, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨fun h => h.elim Or.inl fun he => Or.inr ⟨he ▸ hz_le, he⟩,
          fun h => h.elim Or.inl fun ⟨_, he⟩ => Or.inr he⟩
      | none =>
        rw [hsc_eq] at hsc
        have ha3_big : limit < a3 := by
          by_contra hle; push Not at hle
          have ha3_ge_st : st ≤ a3 := by
            by_cases hw_le : width a3 ≤ w
            · exact absurd ha3_pal (hno_short a3 ha3_gt hle (ha3_notQ hle) hw_le)
            · exact max_le (long_pal_ge p w a3 hw_pos hp_lt (by omega) ((hpal_eq a3).mp ha3_pal)) (by omega)
          rcases hsc a3 ha3_ge_st (by omega) with h | h
          · exact absurd ((hQ a3 hle).mp h) (ha3_notQ hle)
          · exact h ((hpal_eq a3).mp ha3_pal)
        intro x
        exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, h2⟩ => by omega⟩

private lemma next_spec (used target : ℕ) :
    ∀ (fuel x : ℕ),
      x ≤ target → target < x + fuel →
      used.testBit target = false →
      (∀ y, x ≤ y → y < target → used.testBit y = true) →
      next used x fuel = target
  | 0, x, h1, h2, _, _ => by omega
  | fuel + 1, x, h1, h2, hfree, hprev => by
    unfold next
    by_cases hx : x = target
    · subst hx; simp [hfree]
    · rw [if_pos (hprev x le_rfl (by omega))]
      exact next_spec used target fuel (x + 1) (by omega) (by omega) hfree
        (fun y hy1 hy2 => hprev y (by omega) hy2)

/-! ### Existence, uniqueness, bijectivity, and simulation bridge -/

private lemma exists_next_term (prev : List ℕ) (n : ℕ) (a0 a1 : ℕ) :
    ∃ c : ℕ, c ∉ prev ∧ (n % 3 = 2 → IsTriplePal a0 a1 c) := by
  let M := prev.sum + 1
  by_cases hmod : n % 3 = 2
  · let pref := decDigits a0 ++ decDigits a1
    let ds := List.replicate M 1 ++ pref.reverse
    let c := fromBE ds 0
    have hds_lt : ∀ d ∈ ds, d < 10 := fun d hd => by
      simp only [ds, List.mem_append, List.mem_replicate, List.mem_reverse, pref] at hd
      rcases hd with ⟨_, rfl⟩ | h | h
      · norm_num
      · exact decDigits_lt_ten a0 d h
      · exact decDigits_lt_ten a1 d h
    have hds_ne : ds ≠ [] := by
      intro he; have := congrArg List.length he; simp [ds, M] at this
    have hds_head : ∀ d rest, ds = d :: rest → d ≠ 0 := by
      intro d rest he
      have hM : M = prev.sum + 1 := rfl
      cases hrep : List.replicate M 1 with
      | nil => have := congrArg List.length hrep; simp [M] at this
      | cons e es =>
        have : e = 1 := by
          have : e ∈ List.replicate M 1 := by rw [hrep]; simp
          exact (List.mem_replicate.mp this).2
        simp [ds, hrep] at he; rcases he with ⟨rfl, _⟩; omega
    have hdig : decDigits c = ds := decDigits_ofDigits_rev ds hds_lt hds_ne hds_head
    have hpal : IsTriplePal a0 a1 c := by
      unfold IsTriplePal
      rw [hdig]
      change (pref ++ (List.replicate M 1 ++ pref.reverse)).reverse =
        pref ++ (List.replicate M 1 ++ pref.reverse)
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have hgt : ∀ x ∈ prev, x < c := by
      intro x hx
      have hx_le : x ≤ prev.sum := List.le_sum_of_mem hx
      have hlen : M ≤ ds.length := by simp [ds]
      have hpow_ge : M ≤ 10 ^ (M - 1) := by
        have h : ∀ k : ℕ, k + 1 ≤ 10 ^ k := fun k => by
          induction k with
          | zero => norm_num
          | succ k ih => rw [pow_succ]; omega
        have := h (M - 1)
        have hM1 : M - 1 + 1 = M := by simp [M]
        omega
      have hc_lo : 10 ^ (ds.length - 1) ≤ c := by
        have hc_pos : 0 < c := by
          by_contra hz; push Not at hz; have hc0 : c = 0 := by omega
          rw [hc0] at hdig; simp [decDigits] at hdig
          have hlen1 := congrArg List.length hdig; simp [ds, pref] at hlen1
          have := width_pos a0; rw [width_eq] at this; omega
        rw [← (by rw [width_eq, hdig] : width c = ds.length)]
        exact pow_width_sub_one_le c hc_pos
      have : 10 ^ (M - 1) ≤ 10 ^ (ds.length - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact ⟨c, fun hm => lt_irrefl c (hgt c hm), fun _ => hpal⟩
  · refine ⟨M, ?_, fun h => absurd h hmod⟩
    intro hm
    have := List.le_sum_of_mem hm
    omega

private noncomputable def buildSeq : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := buildSeq n
    let a0 := prev.getD (n - 2) 0
    let a1 := prev.getD (n - 1) 0
    let c := @Nat.find (fun c => c ∉ prev ∧ (n % 3 = 2 → IsTriplePal a0 a1 c))
      (Classical.decPred _) (exists_next_term prev n a0 a1)
    prev ++ [c]

private lemma buildSeq_length (n : ℕ) : (buildSeq n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildSeq, ih]

private lemma buildSeq_prefix (m n : ℕ) (h : m ≤ n) : buildSeq m <+: buildSeq n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans ⟨_, rfl⟩

private noncomputable def canonA (n : ℕ) : ℕ := (buildSeq (n + 1)).getD n 0

private lemma buildSeq_eq_map (n : ℕ) : buildSeq n = (List.range n).map canonA := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    simp only [buildSeq]
    have hc : canonA n = (buildSeq (n + 1)).getD n 0 := rfl
    have hget : (buildSeq n ++ [@Nat.find (fun c => c ∉ buildSeq n ∧
        (n % 3 = 2 → IsTriplePal ((buildSeq n).getD (n - 2) 0) ((buildSeq n).getD (n - 1) 0) c))
        (Classical.decPred _) (exists_next_term (buildSeq n) n _ _)]).getD n 0 =
        @Nat.find (fun c => c ∉ buildSeq n ∧
          (n % 3 = 2 → IsTriplePal ((buildSeq n).getD (n - 2) 0) ((buildSeq n).getD (n - 1) 0) c))
          (Classical.decPred _) (exists_next_term (buildSeq n) n _ _) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [buildSeq_length])]
      simp [buildSeq_length]
    rw [hc, buildSeq, hget]

private lemma canonA_getD (k n : ℕ) (hk : k < n) : (buildSeq n).getD k 0 = canonA k := by
  rw [buildSeq_eq_map n, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private lemma exists_a371113 : ∃ a : ℕ → ℕ, IsA371113 a := by
  refine ⟨canonA, ?_, ?_⟩
  · unfold canonA buildSeq
    simp only [List.getD_eq_getElem?_getD]
    change @Nat.find (fun c => c ∉ ([] : List ℕ) ∧ (0 % 3 = 2 → _)) (Classical.decPred _) _ = 0
    exact Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) _ 0 ⟨by simp, by norm_num⟩)
  · intro n
    have hprev : (List.range n).map canonA = buildSeq n := (buildSeq_eq_map n).symm
    have hc_eq : canonA n = @Nat.find (fun c => c ∉ buildSeq n ∧
        (n % 3 = 2 → IsTriplePal ((buildSeq n).getD (n - 2) 0) ((buildSeq n).getD (n - 1) 0) c))
        (Classical.decPred _) (exists_next_term (buildSeq n) n _ _) := by
      unfold canonA
      rw [buildSeq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [buildSeq_length])]
      simp [buildSeq_length]
    have hspec := @Nat.find_spec (fun c => c ∉ buildSeq n ∧
        (n % 3 = 2 → IsTriplePal ((buildSeq n).getD (n - 2) 0) ((buildSeq n).getD (n - 1) 0) c))
        (Classical.decPred _) (exists_next_term (buildSeq n) n _ _)
    rw [hprev]
    refine ⟨hc_eq ▸ hspec.1, fun hmod => ?_, fun c hc => ?_⟩
    · have h2 : (buildSeq n).getD (n - 2) 0 = canonA (n - 2) := canonA_getD (n - 2) n (by omega)
      have h1 : (buildSeq n).getD (n - 1) 0 = canonA (n - 1) := canonA_getD (n - 1) n (by omega)
      rw [← h2, ← h1, hc_eq]; exact hspec.2 hmod
    · have hmin := @Nat.find_min (fun c => c ∉ buildSeq n ∧
          (n % 3 = 2 → IsTriplePal ((buildSeq n).getD (n - 2) 0) ((buildSeq n).getD (n - 1) 0) c))
          (Classical.decPred _) (exists_next_term (buildSeq n) n _ _) c (hc_eq ▸ hc)
      by_cases hm : c ∈ buildSeq n
      · exact Or.inl hm
      · right
        have hnot : ¬ (n % 3 = 2 → IsTriplePal ((buildSeq n).getD (n - 2) 0) ((buildSeq n).getD (n - 1) 0) c) :=
          fun hi => hmin ⟨hm, hi⟩
        push Not at hnot
        have h2 : (buildSeq n).getD (n - 2) 0 = canonA (n - 2) := canonA_getD (n - 2) n (by omega)
        have h1 : (buildSeq n).getD (n - 1) 0 = canonA (n - 1) := canonA_getD (n - 1) n (by omega)
        exact ⟨hnot.1, by rw [← h2, ← h1]; exact hnot.2⟩

private lemma unique_a371113 (a b : ℕ → ℕ) (ha : IsA371113 a) (hb : IsA371113 b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hprev : (List.range n).map a = (List.range n).map b :=
      List.map_congr_left fun k hk => ih k (List.mem_range.mp hk)
    have h2 : a (n - 2) = b (n - 2) := if h0 : n = 0 then by subst h0; exact ha.1.trans hb.1.symm
      else ih (n - 2) (by omega)
    have h1 : a (n - 1) = b (n - 1) := if h0 : n = 0 then by subst h0; exact ha.1.trans hb.1.symm
      else ih (n - 1) (by omega)
    have ⟨han, hapal, hamin⟩ := ha.2 n
    have ⟨hbn, hbpal, hbmin⟩ := hb.2 n
    rw [hprev] at han hamin
    rw [h2, h1] at hapal hamin
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hbmin (a n) hlt with h | ⟨hm, hnp⟩
      · exact han h
      · exact hnp (hapal hm)
    · rcases hamin (b n) hgt with h | ⟨hm, hnp⟩
      · exact hbn h
      · exact hnp (hbpal hm)

private lemma bijective_a371113 (a : ℕ → ℕ) (ha : IsA371113 a) : Function.Bijective a := by
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ha.2 j).1 (by rw [List.mem_map]; exact ⟨i, List.mem_range.mpr hlt, hij⟩)
    · exact (ha.2 i).1 (by rw [List.mem_map]; exact ⟨j, List.mem_range.mpr hgt, hij.symm⟩)
  refine ⟨hinj, ?_⟩
  intro v
  by_contra hmiss
  push Not at hmiss
  have hlt : ∀ k : ℕ, a (3 * k) < v := by
    intro k
    by_contra hge; push Not at hge
    have hgt : v < a (3 * k) := lt_of_le_of_ne hge (hmiss (3 * k)).symm
    rcases (ha.2 (3 * k)).2.2 v hgt with hm | ⟨hmod, _⟩
    · rw [List.mem_map] at hm; obtain ⟨i, _, hi⟩ := hm; exact hmiss i hi
    · omega
  have hsub : (Finset.range (v + 1)).image (fun k => a (3 * k)) ⊆ Finset.range v := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact Finset.mem_range.mpr (hlt k)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun i j he => by have := hinj he; omega),
    Finset.card_range, Finset.card_range] at hcard
  omega

private lemma bound_non_third (a : ℕ → ℕ) (ha : IsA371113 a) (n : ℕ) (hmod : n % 3 ≠ 2) :
    a n ≤ n := by
  by_contra hgt; push Not at hgt
  have hsub : Finset.range (n + 1) ⊆ (Finset.range n).image a := by
    intro c hc
    have hlt : c < a n := by rw [Finset.mem_range] at hc; omega
    rcases (ha.2 n).2.2 c hlt with hm | ⟨hm, _⟩
    · rw [List.mem_map] at hm; obtain ⟨i, hi, rfl⟩ := hm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (List.mem_range.mp hi), rfl⟩
    · exact absurd hm hmod
  have hcard := le_trans (Finset.card_le_card hsub) Finset.card_image_le
  rw [Finset.card_range, Finset.card_range] at hcard
  omega

private lemma run_inv (a : ℕ → ℕ) (ha : IsA371113 a) (L : ℕ) :
    ∀ j : ℕ, 3 * j ≤ L →
      let s := run L j (0, 0)
      s.1 = a (3 * j) ∧
      (∀ t < 3 * j, t % 3 ≠ 2 → a t < s.1) ∧
      (∀ x, x ≤ L → (s.2.testBit x = true ↔ ∃ t < 3 * j, t % 3 = 2 ∧ a t = x)) := by
  have hinv : ∀ j : ℕ, ∀ (s : ℕ × ℕ), 3 * (j + 1) ≤ L →
      (s.1 = a (3 * j) ∧
        (∀ t < 3 * j, t % 3 ≠ 2 → a t < s.1) ∧
        (∀ x, x ≤ L → (s.2.testBit x = true ↔ ∃ t < 3 * j, t % 3 = 2 ∧ a t = x))) →
      let s' := advance L s
      s'.1 = a (3 * (j + 1)) ∧
      (∀ t < 3 * (j + 1), t % 3 ≠ 2 → a t < s'.1) ∧
      (∀ x, x ≤ L → (s'.2.testBit x = true ↔ ∃ t < 3 * (j + 1), t % 3 = 2 ∧ a t = x)) := by
    intro j s hL ⟨hs1, hlt_non, hbits⟩
    have hprev_iff : ∀ x t0,
        (x ∈ (List.range t0).map a ↔ ∃ t < t0, a t = x) := fun x t0 => by
      simp [List.mem_map, List.mem_range]
    have ha_lt_b : a (3 * j) < a (3 * j + 1) := by
      by_contra hle; push Not at hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · rcases (ha.2 (3 * j)).2.2 (a (3 * j + 1)) hlt with hm | ⟨hm, _⟩
        · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
          exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
        · omega
      · exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨3 * j, by omega, heq.symm⟩)
    have hb_le : a (3 * j + 1) ≤ L := le_trans (bound_non_third a ha (3 * j + 1) (by omega)) (by omega)
    have hb_free : s.2.testBit (a (3 * j + 1)) = false := by
      rw [Bool.eq_false_iff, ne_eq, hbits _ hb_le]
      rintro ⟨t, ht, _, hta⟩
      exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
    have hb_prev : ∀ y, s.1 + 1 ≤ y → y < a (3 * j + 1) → s.2.testBit y = true := by
      intro y hy1 hy2
      rw [hbits y (by omega)]
      rcases (ha.2 (3 * j + 1)).2.2 y hy2 with hm | ⟨hm, _⟩
      · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
        by_cases htm : t % 3 = 2
        · exact ⟨t, by omega, htm, hta⟩
        · by_cases ht3 : t < 3 * j
          · have := hlt_non t ht3 htm; omega
          · have : t = 3 * j := by omega
            rw [this] at hta; omega
      · omega
    have hb_eq : next s.2 (s.1 + 1) (L + 1) = a (3 * j + 1) :=
      next_spec s.2 (a (3 * j + 1)) (L + 1) (s.1 + 1) (by omega) (by omega) hb_free hb_prev
    have hb_lt_a3 : a (3 * j + 1) < a (3 * j + 2) := by
      by_contra hle; push Not at hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · rcases (ha.2 (3 * j + 1)).2.2 (a (3 * j + 2)) hlt with hm | ⟨hm, _⟩
        · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
          exact (ha.2 (3 * j + 2)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
        · omega
      · exact (ha.2 (3 * j + 2)).1 ((hprev_iff _ _).mpr ⟨3 * j + 1, by omega, heq.symm⟩)
    have ha3_notQ : a (3 * j + 2) ≤ L → ¬ (∃ t < 3 * j, t % 3 = 2 ∧ a t = a (3 * j + 2)) := by
      rintro _ ⟨t, ht, _, hta⟩
      exact (ha.2 (3 * j + 2)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
    have ha3_pal : IsTriplePal (a (3 * j)) (a (3 * j + 1)) (a (3 * j + 2)) := by
      have := (ha.2 (3 * j + 2)).2.1 (by omega)
      simpa [show 3 * j + 2 - 2 = 3 * j by omega, show 3 * j + 2 - 1 = 3 * j + 1 by omega] using this
    have ha3_min : ∀ c, c < a (3 * j + 2) →
        c ≤ a (3 * j + 1) ∨ (∃ t < 3 * j, t % 3 = 2 ∧ a t = c) ∨
        ¬ IsTriplePal (a (3 * j)) (a (3 * j + 1)) c := by
      intro c hc
      by_cases hcb : c ≤ a (3 * j + 1)
      · exact Or.inl hcb
      · rcases (ha.2 (3 * j + 2)).2.2 c hc with hm | ⟨_, hnp⟩
        · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
          by_cases htm : t % 3 = 2
          · exact Or.inr (Or.inl ⟨t, by omega, htm, hta⟩)
          · exfalso
            by_cases ht3 : t < 3 * j
            · have := hlt_non t ht3 htm; omega
            · have : t = 3 * j ∨ t = 3 * j + 1 := by omega
              rcases this with rfl | rfl <;> omega
        · right; right
          simpa [show 3 * j + 2 - 2 = 3 * j by omega, show 3 * j + 2 - 1 = 3 * j + 1 by omega] using hnp
    set used' := addThird L s.2 s.1 (a (3 * j + 1))
    have hused'_spec : ∀ x, used'.testBit x = true ↔
        s.2.testBit x = true ∨ (x ≤ L ∧ x = a (3 * j + 2)) := by
      have hadd := addThird_spec' L s.2 (a (3 * j)) (a (3 * j + 1)) (a (3 * j + 2))
        (fun x => ∃ t < 3 * j, t % 3 = 2 ∧ a t = x) hbits hb_lt_a3 ha3_notQ ha3_pal ha3_min
      rw [← hs1] at hadd
      exact hadd
    have hbits' : ∀ x, x ≤ L → (used'.testBit x = true ↔ ∃ t < 3 * (j + 1), t % 3 = 2 ∧ a t = x) := by
      intro x hx
      rw [hused'_spec x, hbits x hx]
      constructor
      · rintro (⟨t, ht, htm, hta⟩ | ⟨_, rfl⟩)
        · exact ⟨t, by omega, htm, hta⟩
        · exact ⟨3 * j + 2, by omega, by omega, rfl⟩
      · rintro ⟨t, ht, htm, hta⟩
        by_cases ht3 : t < 3 * j
        · exact Or.inl ⟨t, ht3, htm, hta⟩
        · have : t = 3 * j + 2 := by omega
          subst this; exact Or.inr ⟨hx, hta.symm⟩
    have hb_lt_a3next : a (3 * j + 1) < a (3 * (j + 1)) := by
      by_contra hle; push Not at hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · rcases (ha.2 (3 * j + 1)).2.2 (a (3 * (j + 1))) hlt with hm | ⟨hm, _⟩
        · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
          exact (ha.2 (3 * (j + 1))).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
        · omega
      · exact (ha.2 (3 * (j + 1))).1 ((hprev_iff _ _).mpr ⟨3 * j + 1, by omega, heq.symm⟩)
    have ha3next_le : a (3 * (j + 1)) ≤ L :=
      le_trans (bound_non_third a ha (3 * (j + 1)) (by omega)) hL
    have ha3next_free : used'.testBit (a (3 * (j + 1))) = false := by
      rw [Bool.eq_false_iff, ne_eq, hbits' _ ha3next_le]
      rintro ⟨t, ht, _, hta⟩
      exact (ha.2 (3 * (j + 1))).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
    have ha3next_prev : ∀ y, a (3 * j + 1) + 1 ≤ y → y < a (3 * (j + 1)) → used'.testBit y = true := by
      intro y hy1 hy2
      rw [hbits' y (by omega)]
      rcases (ha.2 (3 * (j + 1))).2.2 y hy2 with hm | ⟨hm, _⟩
      · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
        by_cases htm : t % 3 = 2
        · exact ⟨t, by omega, htm, hta⟩
        · by_cases ht3 : t < 3 * j
          · have := hlt_non t ht3 htm; omega
          · have : t = 3 * j ∨ t = 3 * j + 1 := by omega
            rcases this with rfl | rfl <;> omega
      · omega
    have hnext_eq : next used' (a (3 * j + 1) + 1) (L + 1) = a (3 * (j + 1)) :=
      next_spec used' (a (3 * (j + 1))) (L + 1) (a (3 * j + 1) + 1) (by omega) (by omega)
        ha3next_free ha3next_prev
    have hlt_non' : ∀ t < 3 * (j + 1), t % 3 ≠ 2 → a t < a (3 * (j + 1)) := by
      intro t ht htm
      by_cases ht3 : t < 3 * j
      · have := hlt_non t ht3 htm; omega
      · have : t = 3 * j ∨ t = 3 * j + 1 := by omega
        rcases this with rfl | rfl <;> omega
    dsimp [advance]
    rw [hb_eq]
    exact ⟨hnext_eq, fun t ht htm => by rw [hnext_eq]; exact hlt_non' t ht htm, hbits'⟩
  have hrun_add : ∀ n m s, run L (n + m) s = run L m (run L n s) := by
    intro n; induction n with
    | zero => intro m s; simp [run]
    | succ n ih => intro m s; rw [Nat.succ_add]; exact ih m (advance L s)
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨ha.1.symm, fun t ht => by omega, fun x _ => by simp [run]⟩
  | succ j ih =>
    intro hL
    have heq : run L (j + 1) (0, 0) = advance L (run L j (0, 0)) := by
      rw [hrun_add j 1 (0, 0)]; rfl
    rw [heq]
    exact hinv j (run L j (0, 0)) hL (ih (by omega))

private lemma firstPair_eq (a : ℕ → ℕ) (ha : IsA371113 a) (k : ℕ) :
    firstPair k = (a (3 * k), a (3 * k + 1)) := by
  set L := 3 * k + 1
  obtain ⟨hs1, hlt_non, hbits⟩ := run_inv a ha L k (by omega)
  have hprev_iff : ∀ x t0,
      (x ∈ (List.range t0).map a ↔ ∃ t < t0, a t = x) := fun x t0 => by
    simp [List.mem_map, List.mem_range]
  have ha_lt_b : a (3 * k) < a (3 * k + 1) := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · rcases (ha.2 (3 * k)).2.2 (a (3 * k + 1)) hlt with hm | ⟨hm, _⟩
      · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
        exact (ha.2 (3 * k + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
      · omega
    · exact (ha.2 (3 * k + 1)).1 ((hprev_iff _ _).mpr ⟨3 * k, by omega, heq.symm⟩)
  have hb_le : a (3 * k + 1) ≤ L := bound_non_third a ha (3 * k + 1) (by omega)
  have hb_free : (run L k (0, 0)).2.testBit (a (3 * k + 1)) = false := by
    rw [Bool.eq_false_iff, ne_eq, hbits _ hb_le]
    rintro ⟨t, ht, _, hta⟩
    exact (ha.2 (3 * k + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
  have hb_prev : ∀ y, (run L k (0, 0)).1 + 1 ≤ y → y < a (3 * k + 1) →
      (run L k (0, 0)).2.testBit y = true := by
    intro y hy1 hy2
    rw [hbits y (by omega)]
    rcases (ha.2 (3 * k + 1)).2.2 y hy2 with hm | ⟨hm, _⟩
    · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
      by_cases htm : t % 3 = 2
      · exact ⟨t, by omega, htm, hta⟩
      · by_cases ht3 : t < 3 * k
        · have := hlt_non t ht3 htm; omega
        · have : t = 3 * k := by omega
          rw [this] at hta; omega
    · omega
  unfold firstPair
  change ((run L k (0, 0)).1, next (run L k (0, 0)).2 ((run L k (0, 0)).1 + 1) (L + 1)) = _
  rw [next_spec _ (a (3 * k + 1)) (L + 1) _ (by omega) (by omega) hb_free hb_prev, hs1]

/-! ### Elementary digit certificate for `a 48510 = 32631 ∧ a 48511 = 32634` -/

private def rev2 (n : ℕ) : ℕ := (n % 10) * 10 + n / 10
private def rev3 (n : ℕ) : ℕ := (n % 10) * 100 + ((n / 10) % 10) * 10 + n / 100
private def rev4 (n : ℕ) : ℕ :=
  (n % 10) * 1000 + ((n / 10) % 10) * 100 + ((n / 100) % 10) * 10 + n / 1000
private def rev5 (n : ℕ) : ℕ :=
  (n % 10) * 10000 + ((n / 10) % 10) * 1000 + ((n / 100) % 10) * 100 +
  ((n / 1000) % 10) * 10 + n / 10000

private lemma decDigits_1 (n : ℕ) (h : n < 10) : decDigits n = [n] := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · have hw := decDigits_eq_pad_of_bounds 1 n (by omega) (by norm_num; omega) (by simpa using h)
    rw [hw]; simp [padDigits, Nat.mod_eq_of_lt h]

private lemma decDigits_2 (n : ℕ) (h1 : 10 ≤ n) (h2 : n < 100) :
    decDigits n = [n / 10, n % 10] := by
  have hw := decDigits_eq_pad_of_bounds 2 n (by omega) (by norm_num; omega) (by norm_num; omega)
  rw [hw]; simp [padDigits]; omega

private lemma decDigits_3 (n : ℕ) (h1 : 100 ≤ n) (h2 : n < 1000) :
    decDigits n = [n / 100, (n / 10) % 10, n % 10] := by
  have hw := decDigits_eq_pad_of_bounds 3 n (by omega) (by norm_num; omega) (by norm_num; omega)
  rw [hw]; simp [padDigits, Nat.div_div_eq_div_mul]; omega

private lemma decDigits_4 (n : ℕ) (h1 : 1000 ≤ n) (h2 : n < 10000) :
    decDigits n = [n / 1000, (n / 100) % 10, (n / 10) % 10, n % 10] := by
  have hw := decDigits_eq_pad_of_bounds 4 n (by omega) (by norm_num; omega) (by norm_num; omega)
  rw [hw]; simp [padDigits, Nat.div_div_eq_div_mul]; omega

private lemma decDigits_5 (n : ℕ) (h1 : 10000 ≤ n) (h2 : n < 100000) :
    decDigits n = [n / 10000, (n / 1000) % 10, (n / 100) % 10, (n / 10) % 10, n % 10] := by
  have hw := decDigits_eq_pad_of_bounds 5 n (by omega) (by norm_num; omega) (by norm_num; omega)
  rw [hw]; simp [padDigits, Nat.div_div_eq_div_mul]; omega

private lemma d2_digits (a b : ℕ) (_ha : a < 10) (hb : b < 10) :
    (a * 10 + b) / 10 = a ∧ (a * 10 + b) % 10 = b := by omega

private lemma d3_digits (a b c : ℕ) (_ha : a < 10) (hb : b < 10) (hc : c < 10) :
    (a * 100 + b * 10 + c) / 100 = a ∧
    ((a * 100 + b * 10 + c) / 10) % 10 = b ∧
    (a * 100 + b * 10 + c) % 10 = c := by omega

private lemma d4_digits (a b c d : ℕ) (_ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) :
    (a * 1000 + b * 100 + c * 10 + d) / 1000 = a ∧
    ((a * 1000 + b * 100 + c * 10 + d) / 100) % 10 = b ∧
    ((a * 1000 + b * 100 + c * 10 + d) / 10) % 10 = c ∧
    (a * 1000 + b * 100 + c * 10 + d) % 10 = d := by omega

private lemma d5_digits (a b c d e : ℕ)
    (_ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) (he : e < 10) :
    (a * 10000 + b * 1000 + c * 100 + d * 10 + e) / 10000 = a ∧
    ((a * 10000 + b * 1000 + c * 100 + d * 10 + e) / 1000) % 10 = b ∧
    ((a * 10000 + b * 1000 + c * 100 + d * 10 + e) / 100) % 10 = c ∧
    ((a * 10000 + b * 1000 + c * 100 + d * 10 + e) / 10) % 10 = d ∧
    (a * 10000 + b * 1000 + c * 100 + d * 10 + e) % 10 = e := by omega

private lemma eq_of_d2 (a b : ℕ) (_ha : a < 100) (_hb : b < 100)
    (h1 : a / 10 = b / 10) (h0 : a % 10 = b % 10) : a = b := by omega

private lemma eq_of_d3 (a b : ℕ) (ha : a < 1000) (hb : b < 1000)
    (h2 : a / 100 = b / 100) (h1 : (a / 10) % 10 = (b / 10) % 10) (h0 : a % 10 = b % 10) :
    a = b := by omega

private lemma eq_of_d4 (a b : ℕ) (ha : a < 10000) (hb : b < 10000)
    (h3 : a / 1000 = b / 1000) (h2 : (a / 100) % 10 = (b / 100) % 10)
    (h1 : (a / 10) % 10 = (b / 10) % 10) (h0 : a % 10 = b % 10) : a = b := by omega

private lemma eq_of_d5 (a b : ℕ) (ha : a < 100000) (hb : b < 100000)
    (h4 : a / 10000 = b / 10000) (h3 : (a / 1000) % 10 = (b / 1000) % 10)
    (h2 : (a / 100) % 10 = (b / 100) % 10) (h1 : (a / 10) % 10 = (b / 10) % 10)
    (h0 : a % 10 = b % 10) : a = b := by omega

private lemma width_bounds_of (n lo hi : ℕ) (h1 : 10 ^ lo ≤ n) (h2 : n < 10 ^ hi) :
    lo + 1 ≤ width n ∧ width n ≤ hi := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h1
  constructor
  · by_contra hlt; push Not at hlt
    have hp : 10 ^ width n ≤ 10 ^ lo := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := lt_pow_width n; omega
  · by_contra hgt; push Not at hgt
    have hp : 10 ^ hi ≤ 10 ^ (width n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := pow_width_sub_one_le n hn; omega

private lemma pal_11_char (x y c : ℕ) (hx : x < 10) (hy : y < 10) (hxy : x < y)
    (h1 : y < c) (h2 : c ≤ y * 10 + x) :
    IsTriplePal x y c ↔ c = y * 10 + x := by
  have hcw : width c = 1 ∨ width c = 2 := by
    have ⟨a, b⟩ := width_bounds_of c 0 2 (by norm_num; omega) (by norm_num; omega)
    omega
  constructor
  · intro hp
    rcases hcw with hw | hw
    · have hc1 : c < 10 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_1 x hx, decDigits_1 y hy, decDigits_1 c hc1] at hp
      simp at hp; omega
    · have hc1 : 10 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 100 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_1 x hx, decDigits_1 y hy, decDigits_2 c hc1 hc2] at hp
      simp at hp; omega
  · rintro rfl
    unfold IsTriplePal
    rw [decDigits_1 x hx, decDigits_1 y hy, decDigits_2 (y * 10 + x) (by omega) (by omega)]
    simp; omega

private lemma pal_22_char (x y c : ℕ) (hx1 : 10 ≤ x) (hx2 : x < 100)
    (hy1 : 10 ≤ y) (hy2 : y < 100) (h1 : y < c) (h2 : c ≤ (y / 10) * 100 + rev2 x) :
    IsTriplePal x y c ↔ (y = rev2 y ∧ c = rev2 x) ∨ c = (y / 10) * 100 + rev2 x := by
  have hrev_x : rev2 x < 100 := by unfold rev2; omega
  have hcw : width c = 2 ∨ width c = 3 := by
    have ⟨a, b⟩ := width_bounds_of c 1 3 (by norm_num; omega) (by norm_num; omega)
    omega
  have hr2 : rev2 x = (x % 10) * 10 + x / 10 := rfl
  constructor
  · intro hp
    rcases hcw with hw | hw
    · have hc1 : 10 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 100 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_2 x hx1 hx2, decDigits_2 y hy1 hy2, decDigits_2 c hc1 hc2] at hp
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.cons.injEq, and_true] at hp
      obtain ⟨hc0, hc1', hy0, _, _, _⟩ := hp
      obtain ⟨hd1, hd0⟩ := d2_digits (x % 10) (x / 10) (by omega) (by omega)
      left; constructor
      · unfold rev2; omega
      · rw [hr2]; exact eq_of_d2 c _ hc2 (by omega) (by omega) (by omega)
    · have hc1 : 100 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 1000 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_2 x hx1 hx2, decDigits_2 y hy1 hy2, decDigits_3 c hc1 hc2] at hp
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.cons.injEq, and_true] at hp
      obtain ⟨hc0, hc1', hc2', _, _, _⟩ := hp
      obtain ⟨hd2, hd1, hd0⟩ := d3_digits (y / 10) (x % 10) (x / 10) (by omega) (by omega) (by omega)
      right
      have hre : (y / 10) * 100 + rev2 x = (y / 10) * 100 + (x % 10) * 10 + x / 10 := by
        rw [hr2]; ring
      rw [hre]; exact eq_of_d3 c _ hc2 (by omega) (by omega) (by omega) (by omega)
  · rintro (⟨hy, rfl⟩ | rfl)
    · have hy_d : y % 10 = y / 10 := by unfold rev2 at hy; omega
      obtain ⟨hd1, hd0⟩ := d2_digits (x % 10) (x / 10) (by omega) (by omega)
      have hc1 : 10 ≤ rev2 x := by unfold rev2 at *; omega
      rw [hr2] at hc1 hrev_x ⊢
      unfold IsTriplePal
      rw [decDigits_2 x hx1 hx2, decDigits_2 y hy1 hy2, decDigits_2 _ hc1 hrev_x]
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        hd1, hd0, hy_d]
    · obtain ⟨hd2, hd1, hd0⟩ := d3_digits (y / 10) (x % 10) (x / 10) (by omega) (by omega) (by omega)
      have hre : (y / 10) * 100 + rev2 x = (y / 10) * 100 + (x % 10) * 10 + x / 10 := by
        rw [hr2]; ring
      rw [hre]
      unfold IsTriplePal
      rw [decDigits_2 x hx1 hx2, decDigits_2 y hy1 hy2, decDigits_3 _ (by omega) (by omega)]
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        hd2, hd1, hd0]

private lemma pal_33_char (x y c : ℕ) (hx1 : 100 ≤ x) (hx2 : x < 1000)
    (hy1 : 100 ≤ y) (hy2 : y < 1000) (h1 : y < c) (h2 : c ≤ 48511) :
    IsTriplePal x y c ↔
      (y % 10 = y / 100 ∧ c = rev3 x) ∨
      (y % 10 = (y / 10) % 10 ∧ c = (y / 100) * 1000 + rev3 x) ∨
      ((y / 10) % 10 ≠ 0 ∧ c = ((y / 10) % 10) * 10000 + (y / 100) * 1000 + rev3 x) := by
  have hrev_x : rev3 x < 1000 := by unfold rev3; omega
  have hcw : width c = 3 ∨ width c = 4 ∨ width c = 5 := by
    have ⟨a, b⟩ := width_bounds_of c 2 5 (by norm_num; omega) (by norm_num; omega)
    omega
  have hr3 : rev3 x = (x % 10) * 100 + ((x / 10) % 10) * 10 + x / 100 := rfl
  constructor
  · intro hp
    rcases hcw with hw | hw | hw
    · have hc1 : 100 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 1000 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_3 x hx1 hx2, decDigits_3 y hy1 hy2, decDigits_3 c hc1 hc2] at hp
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.cons.injEq, and_true] at hp
      obtain ⟨hc0, hc1', hc2', hy0, _, _, _, _⟩ := hp
      obtain ⟨hd2, hd1, hd0⟩ := d3_digits (x % 10) ((x / 10) % 10) (x / 100) (by omega) (by omega) (by omega)
      left; refine ⟨hy0, ?_⟩
      rw [hr3]; exact eq_of_d3 c _ hc2 (by omega) (by omega) (by omega) (by omega)
    · have hc1 : 1000 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 10000 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_3 x hx1 hx2, decDigits_3 y hy1 hy2, decDigits_4 c hc1 hc2] at hp
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.cons.injEq, and_true] at hp
      obtain ⟨hc0, hc1', hc2', hc3', hy0, _, _, _, _, _⟩ := hp
      obtain ⟨hd3, hd2, hd1, hd0⟩ := d4_digits (y / 100) (x % 10) ((x / 10) % 10) (x / 100)
        (by omega) (by omega) (by omega) (by omega)
      right; left; refine ⟨hy0, ?_⟩
      have hre : (y / 100) * 1000 + rev3 x =
          (y / 100) * 1000 + (x % 10) * 100 + ((x / 10) % 10) * 10 + x / 100 := by rw [hr3]; ring
      rw [hre]; exact eq_of_d4 c _ hc2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hc1 : 10000 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 100000 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_3 x hx1 hx2, decDigits_3 y hy1 hy2, decDigits_5 c hc1 hc2] at hp
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.cons.injEq, and_true] at hp
      obtain ⟨hc0, hc1', hc2', hc3', hc4', _, _, _, _, _⟩ := hp
      obtain ⟨hd4, hd3, hd2, hd1, hd0⟩ := d5_digits ((y / 10) % 10) (y / 100) (x % 10)
        ((x / 10) % 10) (x / 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      right; right; refine ⟨by omega, ?_⟩
      have hre : ((y / 10) % 10) * 10000 + (y / 100) * 1000 + rev3 x =
          ((y / 10) % 10) * 10000 + (y / 100) * 1000 + (x % 10) * 100 + ((x / 10) % 10) * 10 + x / 100 := by
        rw [hr3]; ring
      rw [hre]; exact eq_of_d5 c _ hc2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rintro (⟨hy, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩)
    · obtain ⟨hd2, hd1, hd0⟩ := d3_digits (x % 10) ((x / 10) % 10) (x / 100) (by omega) (by omega) (by omega)
      have hc1 : 100 ≤ rev3 x := by omega
      rw [hr3] at hc1 hrev_x ⊢
      unfold IsTriplePal
      rw [decDigits_3 x hx1 hx2, decDigits_3 y hy1 hy2, decDigits_3 _ hc1 hrev_x]
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        hd2, hd1, hd0, hy]
    · obtain ⟨hd3, hd2, hd1, hd0⟩ := d4_digits (y / 100) (x % 10) ((x / 10) % 10) (x / 100)
        (by omega) (by omega) (by omega) (by omega)
      have hre : (y / 100) * 1000 + rev3 x =
          (y / 100) * 1000 + (x % 10) * 100 + ((x / 10) % 10) * 10 + x / 100 := by rw [hr3]; ring
      rw [hre]
      unfold IsTriplePal
      rw [decDigits_3 x hx1 hx2, decDigits_3 y hy1 hy2, decDigits_4 _ (by omega) (by omega)]
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        hd3, hd2, hd1, hd0, hy]
    · obtain ⟨hd4, hd3, hd2, hd1, hd0⟩ := d5_digits ((y / 10) % 10) (y / 100) (x % 10)
        ((x / 10) % 10) (x / 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hre : ((y / 10) % 10) * 10000 + (y / 100) * 1000 + rev3 x =
          ((y / 10) % 10) * 10000 + (y / 100) * 1000 + (x % 10) * 100 + ((x / 10) % 10) * 10 + x / 100 := by
        rw [hr3]; ring
      rw [hre]
      unfold IsTriplePal
      rw [decDigits_3 x hx1 hx2, decDigits_3 y hy1 hy2, decDigits_5 _ (by omega) (by omega)]
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        hd4, hd3, hd2, hd1, hd0]

private lemma pal_44_char (x y c : ℕ) (hx1 : 1000 ≤ x) (hx2 : x < 10000)
    (hy1 : 1000 ≤ y) (hy2 : y < 10000) (h1 : y < c) (h2 : c ≤ 48511) :
    IsTriplePal x y c ↔
      (y = rev4 y ∧ c = rev4 x) ∨
      ((y / 100) % 10 = y % 10 ∧ c = (y / 1000) * 10000 + rev4 x) := by
  have hrev_x : rev4 x < 10000 := by unfold rev4; omega
  have hcw : width c = 4 ∨ width c = 5 := by
    have ⟨a, b⟩ := width_bounds_of c 3 5 (by norm_num; omega) (by norm_num; omega)
    omega
  have hr4 : rev4 x = (x % 10) * 1000 + ((x / 10) % 10) * 100 + ((x / 100) % 10) * 10 + x / 1000 := rfl
  constructor
  · intro hp
    rcases hcw with hw | hw
    · have hc1 : 1000 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 10000 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_4 x hx1 hx2, decDigits_4 y hy1 hy2, decDigits_4 c hc1 hc2] at hp
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.cons.injEq, and_true] at hp
      obtain ⟨hc0, hc1', hc2', hc3', hy0, hy1', _, _, _, _, _, _⟩ := hp
      obtain ⟨hd3, hd2, hd1, hd0⟩ := d4_digits (x % 10) ((x / 10) % 10) ((x / 100) % 10) (x / 1000)
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨hdy3, hdy2, hdy1, hdy0⟩ := d4_digits (y % 10) ((y / 10) % 10) ((y / 100) % 10) (y / 1000)
        (by omega) (by omega) (by omega) (by omega)
      have hre_y : rev4 y = (y % 10) * 1000 + ((y / 10) % 10) * 100 + ((y / 100) % 10) * 10 + y / 1000 := rfl
      left; constructor
      · rw [hre_y]; exact eq_of_d4 y _ hy2 (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [hr4]; exact eq_of_d4 c _ hc2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hc1 : 10000 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
      have hc2 : c < 100000 := by simpa [hw] using lt_pow_width c
      unfold IsTriplePal at hp
      rw [decDigits_4 x hx1 hx2, decDigits_4 y hy1 hy2, decDigits_5 c hc1 hc2] at hp
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.cons.injEq, and_true] at hp
      obtain ⟨hc0, hc1', hc2', hc3', hc4', hy0, _, _, _, _, _, _⟩ := hp
      obtain ⟨hd4, hd3, hd2, hd1, hd0⟩ := d5_digits (y / 1000) (x % 10) ((x / 10) % 10)
        ((x / 100) % 10) (x / 1000) (by omega) (by omega) (by omega) (by omega) (by omega)
      right; refine ⟨hy0.symm, ?_⟩
      have hre : (y / 1000) * 10000 + rev4 x =
          (y / 1000) * 10000 + (x % 10) * 1000 + ((x / 10) % 10) * 100 + ((x / 100) % 10) * 10 + x / 1000 := by
        rw [hr4]; ring
      rw [hre]; exact eq_of_d5 c _ hc2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rintro (⟨hy, rfl⟩ | ⟨hy, rfl⟩)
    · obtain ⟨hdy3, hdy2, hdy1, hdy0⟩ := d4_digits (y % 10) ((y / 10) % 10) ((y / 100) % 10) (y / 1000)
        (by omega) (by omega) (by omega) (by omega)
      have hre_y : rev4 y = (y % 10) * 1000 + ((y / 10) % 10) * 100 + ((y / 100) % 10) * 10 + y / 1000 := rfl
      have hy3 : y / 1000 = y % 10 := by
        have := congrArg (· / 1000) hy; rw [hre_y, hdy3] at this; exact this
      have hy2' : (y / 100) % 10 = (y / 10) % 10 := by
        have := congrArg (fun n => (n / 100) % 10) hy; rw [hre_y, hdy2] at this; exact this
      obtain ⟨hd3, hd2, hd1, hd0⟩ := d4_digits (x % 10) ((x / 10) % 10) ((x / 100) % 10) (x / 1000)
        (by omega) (by omega) (by omega) (by omega)
      have hc1 : 1000 ≤ rev4 x := by omega
      rw [hr4] at hc1 hrev_x ⊢
      unfold IsTriplePal
      rw [decDigits_4 x hx1 hx2, decDigits_4 y hy1 hy2, decDigits_4 _ hc1 hrev_x]
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        hd3, hd2, hd1, hd0, hy3, hy2']
    · obtain ⟨hd4, hd3, hd2, hd1, hd0⟩ := d5_digits (y / 1000) (x % 10) ((x / 10) % 10)
        ((x / 100) % 10) (x / 1000) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hre : (y / 1000) * 10000 + rev4 x =
          (y / 1000) * 10000 + (x % 10) * 1000 + ((x / 10) % 10) * 100 + ((x / 100) % 10) * 10 + x / 1000 := by
        rw [hr4]; ring
      rw [hre]
      unfold IsTriplePal
      rw [decDigits_4 x hx1 hx2, decDigits_4 y hy1 hy2, decDigits_5 _ (by omega) (by omega)]
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        hd4, hd3, hd2, hd1, hd0, hy]

private lemma pal_55_char (x y c : ℕ) (hx1 : 10000 ≤ x) (hx2 : x < 100000)
    (hy1 : 10000 ≤ y) (hy2 : y < 100000) (h1 : y < c) (h2 : c ≤ 48511) :
    IsTriplePal x y c ↔ y = rev5 y ∧ c = rev5 x := by
  have hw : width c = 5 := by
    have ⟨a, b⟩ := width_bounds_of c 4 5 (by norm_num; omega) (by norm_num; omega)
    omega
  have hc1 : 10000 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
  have hc2 : c < 100000 := by simpa [hw] using lt_pow_width c
  have hr5 : rev5 x = (x % 10) * 10000 + ((x / 10) % 10) * 1000 + ((x / 100) % 10) * 100 +
      ((x / 1000) % 10) * 10 + x / 10000 := rfl
  constructor
  · intro hp
    unfold IsTriplePal at hp
    rw [decDigits_5 x hx1 hx2, decDigits_5 y hy1 hy2, decDigits_5 c hc1 hc2] at hp
    simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
      List.cons.injEq, and_true] at hp
    obtain ⟨hc0, hc1', hc2', hc3', hc4', hy0, hy1', _, _, _, _, _, _, _⟩ := hp
    obtain ⟨hd4, hd3, hd2, hd1, hd0⟩ := d5_digits (x % 10) ((x / 10) % 10) ((x / 100) % 10)
      ((x / 1000) % 10) (x / 10000) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hdy4, hdy3, hdy2, hdy1, hdy0⟩ := d5_digits (y % 10) ((y / 10) % 10) ((y / 100) % 10)
      ((y / 1000) % 10) (y / 10000) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hre_y : rev5 y = (y % 10) * 10000 + ((y / 10) % 10) * 1000 + ((y / 100) % 10) * 100 +
        ((y / 1000) % 10) * 10 + y / 10000 := rfl
    constructor
    · rw [hre_y]
      exact eq_of_d5 y _ hy2 (by omega) (by rw [hdy4]; exact hy0.symm)
        (by rw [hdy3]; exact hy1'.symm) (by rw [hdy2]) (by rw [hdy1]; exact hy1') (by rw [hdy0]; exact hy0)
    · rw [hr5]
      exact eq_of_d5 c _ hc2 (by omega) (by rw [hd4]; exact hc4') (by rw [hd3]; exact hc3')
        (by rw [hd2]; exact hc2') (by rw [hd1]; exact hc1') (by rw [hd0]; exact hc0)
  · rintro ⟨hy, rfl⟩
    obtain ⟨hdy4, hdy3, hdy2, hdy1, hdy0⟩ := d5_digits (y % 10) ((y / 10) % 10) ((y / 100) % 10)
      ((y / 1000) % 10) (y / 10000) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hre_y : rev5 y = (y % 10) * 10000 + ((y / 10) % 10) * 1000 + ((y / 100) % 10) * 100 +
        ((y / 1000) % 10) * 10 + y / 10000 := rfl
    have hy4 : y / 10000 = y % 10 := by
      have := congrArg (· / 10000) hy; rw [hre_y, hdy4] at this; exact this
    have hy3 : (y / 1000) % 10 = (y / 10) % 10 := by
      have := congrArg (fun n => (n / 1000) % 10) hy; rw [hre_y, hdy3] at this; exact this
    obtain ⟨hd4, hd3, hd2, hd1, hd0⟩ := d5_digits (x % 10) ((x / 10) % 10) ((x / 100) % 10)
      ((x / 1000) % 10) (x / 10000) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hr5] at hc1 hc2 ⊢
    unfold IsTriplePal
    rw [decDigits_5 x hx1 hx2, decDigits_5 y hy1 hy2, decDigits_5 _ hc1 hc2]
    simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
      hd4, hd3, hd2, hd1, hd0, hy4, hy3]

private lemma pal_99_100 (c : ℕ) (h1 : 100 < c) (h2 : c ≤ 199) :
    IsTriplePal 99 100 c ↔ c = 199 := by
  have hw : width c = 3 := by
    have ⟨a, b⟩ := width_bounds_of c 2 3 (by norm_num; omega) (by norm_num; omega)
    omega
  have hc1 : 100 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
  have hc2 : c < 1000 := by simpa [hw] using lt_pow_width c
  constructor
  · intro hp
    unfold IsTriplePal at hp
    rw [decDigits_2 99 (by norm_num) (by norm_num), decDigits_3 100 (by norm_num) (by norm_num),
      decDigits_3 c hc1 hc2] at hp
    simp at hp; omega
  · rintro rfl; unfold IsTriplePal
    rw [decDigits_2 99 (by norm_num) (by norm_num), decDigits_3 100 (by norm_num) (by norm_num),
      decDigits_3 199 (by norm_num) (by norm_num)]
    simp

private lemma pal_9999_10000 (c : ℕ) (h1 : 10000 < c) (h2 : c ≤ 19999) :
    IsTriplePal 9999 10000 c ↔ c = 19999 := by
  have hw : width c = 5 := by
    have ⟨a, b⟩ := width_bounds_of c 4 5 (by norm_num; omega) (by norm_num; omega)
    omega
  have hc1 : 10000 ≤ c := by simpa [hw] using pow_width_sub_one_le c (by omega)
  have hc2 : c < 100000 := by simpa [hw] using lt_pow_width c
  constructor
  · intro hp
    unfold IsTriplePal at hp
    rw [decDigits_4 9999 (by norm_num) (by norm_num), decDigits_5 10000 (by norm_num) (by norm_num),
      decDigits_5 c hc1 hc2] at hp
    simp at hp; omega
  · rintro rfl; unfold IsTriplePal
    rw [decDigits_4 9999 (by norm_num) (by norm_num), decDigits_5 10000 (by norm_num) (by norm_num),
      decDigits_5 19999 (by norm_num) (by norm_num)]
    simp

private lemma rev4_succ_lt (x : ℕ) (h1 : 1000 ≤ x) (h2 : x + 1 < 10000)
    (hpal : x + 1 = rev4 (x + 1)) : rev4 x < x + 1 := by
  have hmod : (x + 1) % 10 = (x + 1) / 1000 := by
    have h := congrArg (· / 1000) hpal
    have hd := d4_digits ((x + 1) % 10) (((x + 1) / 10) % 10) (((x + 1) / 100) % 10) ((x + 1) / 1000)
      (by omega) (by omega) (by omega) (by omega)
    rw [show rev4 (x + 1) = ((x + 1) % 10) * 1000 + (((x + 1) / 10) % 10) * 100 +
      (((x + 1) / 100) % 10) * 10 + (x + 1) / 1000 from rfl, hd.1] at h
    exact h.symm
  have hpos : 1 ≤ (x + 1) % 10 := by omega
  have hlt : x % 10 < (x + 1) / 1000 := by omega
  have hr : rev4 x < (x % 10 + 1) * 1000 := by unfold rev4; omega
  have hmul : (x % 10 + 1) * 1000 ≤ ((x + 1) / 1000) * 1000 := Nat.mul_le_mul_right 1000 hlt
  omega

private lemma rev5_succ_lt (x : ℕ) (h1 : 10000 ≤ x) (h2 : x + 1 < 100000)
    (hpal : x + 1 = rev5 (x + 1)) : rev5 x < x + 1 := by
  have hmod : (x + 1) % 10 = (x + 1) / 10000 := by
    have h := congrArg (· / 10000) hpal
    have hd := d5_digits ((x + 1) % 10) (((x + 1) / 10) % 10) (((x + 1) / 100) % 10)
      (((x + 1) / 1000) % 10) ((x + 1) / 10000)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show rev5 (x + 1) = ((x + 1) % 10) * 10000 + (((x + 1) / 10) % 10) * 1000 +
      (((x + 1) / 100) % 10) * 100 + (((x + 1) / 1000) % 10) * 10 + (x + 1) / 10000 from rfl, hd.1] at h
    exact h.symm
  have hpos : 1 ≤ (x + 1) % 10 := by omega
  have hlt : x % 10 < (x + 1) / 10000 := by omega
  have hr : rev5 x < (x % 10 + 1) * 10000 := by unfold rev5; omega
  have hmul : (x % 10 + 1) * 10000 ≤ ((x + 1) / 10000) * 10000 := Nat.mul_le_mul_right 10000 hlt
  omega

private lemma no_pal_44_hi_succ (x c : ℕ) (h1 : 5000 ≤ x + 1) (h2 : x + 1 < 10000)
    (hc1 : x + 1 < c) (hc2 : c ≤ 48511) : ¬ IsTriplePal x (x + 1) c := by
  intro hp
  rw [pal_44_char x (x + 1) c (by omega) (by omega) (by omega) h2 hc1 hc2] at hp
  rcases hp with ⟨hpal, hceq⟩ | ⟨_, hceq⟩
  · have := rev4_succ_lt x (by omega) h2 hpal; omega
  · have : 50000 ≤ ((x + 1) / 1000) * 10000 := by omega
    omega

private lemma no_pal_55_succ (x c : ℕ) (h1 : 10000 ≤ x) (h2 : x + 1 < 100000)
    (hc1 : x + 1 < c) (hc2 : c ≤ 48511) : ¬ IsTriplePal x (x + 1) c := by
  intro hp
  rw [pal_55_char x (x + 1) c h1 (by omega) (by omega) h2 hc1 hc2] at hp
  have := rev5_succ_lt x h1 h2 hp.1; omega

private lemma no_pal_44_lo_w4_succ (x c : ℕ) (h1 : 1000 ≤ x) (h2 : x + 1 < 5000)
    (hc1 : x + 1 < c) (hc2 : c ≤ 48511) :
    IsTriplePal x (x + 1) c → ((x + 1) / 100) % 10 = (x + 1) % 10 ∧ c = ((x + 1) / 1000) * 10000 + rev4 x := by
  intro hp
  rw [pal_44_char x (x + 1) c h1 (by omega) (by omega) (by omega) hc1 hc2] at hp
  rcases hp with ⟨hpal, hceq⟩ | h5
  · have := rev4_succ_lt x h1 (by omega) hpal; omega
  · exact h5

private def U412 : List ℕ := [
  10, 32, 54, 76, 98, 111, 131, 151, 171, 199, 212, 232, 252, 272, 291, 313, 343, 363,
  383, 392, 404, 424, 444, 464, 484, 505, 525, 555, 575, 616, 636, 656, 676, 695, 717, 737,
  757, 787, 796, 808, 828, 848, 868, 888, 909, 929, 949, 969, 1341, 1451, 1781, 2012, 2122, 2132,
  2562, 2672, 3233, 3243, 3673, 3783, 3893, 3992, 4124, 4234, 4674, 4784, 5015, 5345, 5785, 5994, 6236, 6346,
  6786, 6896, 6995, 7017, 7127, 7457, 7567, 8018, 8348, 8458, 8898, 8997, 9129, 9239, 9569, 9679, 9899, 10011,
  10111, 10211, 10311, 10411, 10511, 10611, 10711, 10811, 10911, 11211, 11411, 11611, 11811, 11901, 12031, 12131, 12231, 12312,
  12331, 12512, 12712, 13041, 13113, 13141, 13241, 13341, 13413, 13441, 13613, 13813, 13903, 14051, 14114, 14151, 14251, 14314,
  14351, 14451, 14514, 14551, 14651, 14714, 14751, 14851, 14904, 14951, 15215, 15415, 15615, 15815, 16071, 16116, 16171, 16271,
  16316, 16371, 16471, 16516, 16571, 16671, 16771, 16816, 16906, 17081, 17181, 17217, 17281, 17381, 17417, 17481, 17581, 17617,
  17681, 17781, 17881, 17981, 18218, 18418, 18618, 18818, 19119, 19319, 19519, 19719, 19809, 19999, 20012, 20112, 20212, 20412,
  20512, 20612, 20712, 20812, 20912, 21021, 21221, 21421, 21621, 21821, 22032, 22132, 22232, 22322, 22332, 22432, 22522, 22532,
  22632, 22722, 22732, 22832, 22912, 22932, 23023, 23223, 23423, 23623, 23823, 24052, 24152, 24252, 24324, 24352, 24452, 24552,
  24624, 24824, 24914, 25025, 25062, 25162, 25225, 25262, 25362, 25425, 25462, 25562, 25662, 25725, 26026, 26072, 26172, 26226,
  26272, 26372, 26426, 26472, 26572, 26626, 26672, 26772, 26826, 26872, 26972, 27327, 27527, 27727, 27917, 28028, 28092, 28192,
  28228, 28292, 28392, 28428, 28492, 28592, 28628, 28692, 28792, 28892, 28992, 29002, 29329, 29529, 29729, 29919, 29991, 30013,
  30113, 30213, 30313, 30413, 30513, 30613, 30713, 30813, 30913, 31031, 31331, 31423, 31531, 31731, 32033, 32133, 32233, 32333,
  32432, 32433, 32533, 32632, 32633, 32733, 32832, 32833, 32922, 32933, 33033, 33433, 33633, 33833, 34034, 34053, 34153, 34253,
  34353, 34434, 34453, 34553, 34634, 34653, 34753, 34834, 34853, 34953, 35135, 35335, 35535, 35735, 35763, 35863, 35925, 35963,
  36036, 36436, 36736, 36873, 36973, 37137, 37337, 37537, 37837, 37927, 37983, 38138, 38338, 38538, 38738, 38928, 38993, 39039,
  39439, 39639, 39839, 40014, 40114, 40214, 41024, 41124, 41141, 41224, 41324, 41541, 41741, 41931, 42034, 42042, 42134, 42234,
  42242, 42334, 42434, 42442, 42534, 42634, 42642, 42734, 42834, 42842, 42934, 43043, 43543, 43743, 44044, 44054, 44154, 44244,
  44254, 44354, 44454, 44544, 44554, 44654, 44744, 44754, 44854, 44954, 45145, 45545, 45745, 45764, 45864, 45935, 45964, 46146,
  46546, 46746, 46874, 46936, 46974, 47047, 47247, 47447, 47647, 47847, 48094, 48148, 48194, 48294, 48394, 48494
]

private def H412 : List (ℕ × ℕ × ℕ) := [
  (0, 1, 10), (2, 3, 32), (4, 5, 54), (6, 7, 76), (8, 9, 98), (11, 12, 111), (13, 14, 131), (15, 16, 151),
  (17, 18, 171), (19, 20, 291), (21, 22, 212), (23, 24, 232), (25, 26, 252), (27, 28, 272), (29, 30, 392), (31, 33, 313),
  (34, 35, 343), (36, 37, 363), (38, 39, 383), (40, 41, 404), (42, 43, 424), (44, 45, 444), (46, 47, 464), (48, 49, 484),
  (50, 51, 505), (52, 53, 525), (55, 56, 555), (57, 58, 575), (59, 60, 695), (61, 62, 616), (63, 64, 636), (65, 66, 656),
  (67, 68, 676), (69, 70, 796), (71, 72, 717), (73, 74, 737), (75, 77, 757), (78, 79, 787), (80, 81, 808), (82, 83, 828),
  (84, 85, 848), (86, 87, 868), (88, 89, 888), (90, 91, 909), (92, 93, 929), (94, 95, 949), (96, 97, 969), (99, 100, 199),
  (109, 110, 11901), (112, 113, 11211), (114, 115, 11411), (116, 117, 11611), (118, 119, 11811), (120, 121, 21021), (122, 123, 21221), (124, 125, 21421),
  (126, 127, 21621), (128, 129, 21821), (130, 132, 31031), (133, 134, 31331), (135, 136, 31531), (137, 138, 31731), (139, 140, 41931), (141, 142, 41141),
  (143, 144, 1341), (145, 146, 41541), (147, 148, 41741), (154, 155, 1451), (187, 188, 1781), (210, 211, 2012), (213, 214, 12312), (215, 216, 12512),
  (217, 218, 12712), (219, 220, 22912), (221, 222, 2122), (223, 224, 22322), (225, 226, 22522), (227, 228, 22722), (229, 230, 32922), (231, 233, 2132),
  (234, 235, 32432), (236, 237, 32632), (238, 239, 32832), (240, 241, 42042), (242, 243, 42242), (244, 245, 42442), (246, 247, 42642), (248, 249, 42842),
  (265, 266, 2562), (276, 277, 2672), (299, 300, 3992), (309, 310, 13903), (311, 312, 13113), (314, 315, 13413), (316, 317, 13613), (318, 319, 13813),
  (320, 321, 23023), (322, 323, 23223), (324, 325, 23423), (326, 327, 23623), (328, 329, 23823), (330, 331, 33033), (332, 333, 3233), (334, 335, 33433),
  (336, 337, 33633), (338, 339, 33833), (340, 341, 43043), (342, 344, 3243), (345, 346, 43543), (347, 348, 43743), (376, 377, 3673), (387, 388, 3783),
  (398, 399, 3893), (409, 410, 14904), (411, 412, 14114), (413, 414, 14314), (415, 416, 14514), (417, 418, 14714), (419, 420, 24914), (421, 422, 4124),
  (423, 425, 24324), (426, 427, 24624), (428, 429, 24824), (430, 431, 34034), (432, 433, 4234), (434, 435, 34434), (436, 437, 34634), (438, 439, 34834),
  (440, 441, 44044), (442, 443, 44244), (445, 446, 44544), (447, 448, 44744), (476, 477, 4674), (487, 488, 4784), (499, 500, 5994), (510, 511, 5015),
  (512, 513, 15215), (514, 515, 15415), (516, 517, 15615), (518, 519, 15815), (520, 521, 25025), (522, 523, 25225), (524, 526, 25425), (527, 528, 25725),
  (529, 530, 35925), (531, 532, 35135), (533, 534, 35335), (535, 536, 35535), (537, 538, 35735), (539, 540, 45935), (541, 542, 45145), (543, 544, 5345),
  (545, 546, 45545), (547, 548, 45745), (587, 588, 5785), (599, 600, 6995), (609, 610, 16906), (611, 612, 16116), (613, 614, 16316), (615, 617, 16516),
  (618, 619, 16816), (620, 621, 26026), (622, 623, 26226), (624, 625, 26426), (626, 627, 26626), (628, 629, 26826), (630, 631, 36036), (632, 633, 6236),
  (634, 635, 36436), (637, 638, 36736), (639, 640, 46936), (641, 642, 46146), (643, 644, 6346), (645, 646, 46546), (647, 648, 46746), (687, 688, 6786),
  (698, 699, 6896), (710, 711, 7017), (712, 713, 17217), (714, 715, 17417), (716, 718, 17617), (719, 720, 27917), (721, 722, 7127), (723, 724, 27327),
  (725, 726, 27527), (727, 728, 27727), (729, 730, 37927), (731, 732, 37137), (733, 734, 37337), (735, 736, 37537), (738, 739, 37837), (740, 741, 47047),
  (742, 743, 47247), (744, 745, 47447), (746, 747, 47647), (748, 749, 47847), (754, 755, 7457), (765, 766, 7567), (799, 800, 8997), (810, 811, 8018),
  (812, 813, 18218), (814, 815, 18418), (816, 817, 18618), (818, 819, 18818), (820, 821, 28028), (822, 823, 28228), (824, 825, 28428), (826, 827, 28628),
  (829, 830, 38928), (831, 832, 38138), (833, 834, 38338), (835, 836, 38538), (837, 838, 38738), (841, 842, 48148), (843, 844, 8348), (854, 855, 8458),
  (898, 899, 8898), (908, 910, 19809), (911, 912, 19119), (913, 914, 19319), (915, 916, 19519), (917, 918, 19719), (919, 920, 29919), (921, 922, 9129),
  (923, 924, 29329), (925, 926, 29529), (927, 928, 29729), (930, 931, 39039), (932, 933, 9239), (934, 935, 39439), (936, 937, 39639), (938, 939, 39839),
  (965, 966, 9569), (976, 977, 9679), (998, 999, 9899), (1100, 1101, 10011), (1110, 1111, 10111), (1120, 1121, 10211), (1130, 1131, 10311), (1140, 1141, 10411),
  (1150, 1151, 10511), (1160, 1161, 10611), (1170, 1171, 10711), (1180, 1181, 10811), (1190, 1191, 10911), (1302, 1303, 12031), (1312, 1313, 12131), (1322, 1323, 12231),
  (1332, 1333, 12331), (1403, 1404, 13041), (1413, 1414, 13141), (1423, 1424, 13241), (1433, 1434, 13341), (1443, 1444, 13441), (1504, 1505, 14051), (1514, 1515, 14151),
  (1524, 1525, 14251), (1534, 1535, 14351), (1544, 1545, 14451), (1554, 1555, 14551), (1564, 1565, 14651), (1574, 1575, 14751), (1584, 1585, 14851), (1594, 1595, 14951),
  (1706, 1707, 16071), (1716, 1717, 16171), (1726, 1727, 16271), (1736, 1737, 16371), (1746, 1747, 16471), (1756, 1757, 16571), (1766, 1767, 16671), (1776, 1777, 16771),
  (1807, 1808, 17081), (1817, 1818, 17181), (1827, 1828, 17281), (1837, 1838, 17381), (1847, 1848, 17481), (1857, 1858, 17581), (1867, 1868, 17681), (1877, 1878, 17781),
  (1887, 1888, 17881), (1897, 1898, 17981), (1999, 2000, 29991), (2009, 2010, 29002), (2100, 2101, 20012), (2110, 2111, 20112), (2120, 2121, 20212), (2140, 2141, 20412),
  (2150, 2151, 20512), (2160, 2161, 20612), (2170, 2171, 20712), (2180, 2181, 20812), (2190, 2191, 20912), (2302, 2303, 22032), (2312, 2313, 22132), (2322, 2323, 22232),
  (2332, 2333, 22332), (2342, 2343, 22432), (2352, 2353, 22532), (2362, 2363, 22632), (2372, 2373, 22732), (2382, 2383, 22832), (2392, 2393, 22932), (2504, 2505, 24052),
  (2514, 2515, 24152), (2524, 2525, 24252), (2534, 2535, 24352), (2544, 2545, 24452), (2554, 2555, 24552), (2605, 2606, 25062), (2615, 2616, 25162), (2625, 2626, 25262),
  (2635, 2636, 25362), (2645, 2646, 25462), (2655, 2656, 25562), (2665, 2666, 25662), (2706, 2707, 26072), (2716, 2717, 26172), (2726, 2727, 26272), (2736, 2737, 26372),
  (2746, 2747, 26472), (2756, 2757, 26572), (2766, 2767, 26672), (2776, 2777, 26772), (2786, 2787, 26872), (2796, 2797, 26972), (2908, 2909, 28092), (2918, 2919, 28192),
  (2928, 2929, 28292), (2938, 2939, 28392), (2948, 2949, 28492), (2958, 2959, 28592), (2968, 2969, 28692), (2978, 2979, 28792), (2988, 2989, 28892), (2998, 2999, 28992),
  (3100, 3101, 30013), (3110, 3111, 30113), (3120, 3121, 30213), (3130, 3131, 30313), (3140, 3141, 30413), (3150, 3151, 30513), (3160, 3161, 30613), (3170, 3171, 30713),
  (3180, 3181, 30813), (3190, 3191, 30913), (3241, 3242, 31423), (3302, 3303, 32033), (3312, 3313, 32133), (3322, 3323, 32233), (3332, 3333, 32333), (3342, 3343, 32433),
  (3352, 3353, 32533), (3362, 3363, 32633), (3372, 3373, 32733), (3382, 3383, 32833), (3392, 3393, 32933), (3504, 3505, 34053), (3514, 3515, 34153), (3524, 3525, 34253),
  (3534, 3535, 34353), (3544, 3545, 34453), (3554, 3555, 34553), (3564, 3565, 34653), (3574, 3575, 34753), (3584, 3585, 34853), (3594, 3595, 34953), (3675, 3676, 35763),
  (3685, 3686, 35863), (3695, 3696, 35963), (3786, 3787, 36873), (3796, 3797, 36973), (3897, 3898, 37983), (3998, 3999, 38993), (4100, 4101, 40014), (4110, 4111, 40114),
  (4120, 4121, 40214), (4201, 4202, 41024), (4211, 4212, 41124), (4221, 4222, 41224), (4231, 4232, 41324), (4302, 4303, 42034), (4312, 4313, 42134), (4322, 4323, 42234),
  (4332, 4333, 42334), (4342, 4343, 42434), (4352, 4353, 42534), (4362, 4363, 42634), (4372, 4373, 42734), (4382, 4383, 42834), (4392, 4393, 42934), (4504, 4505, 44054),
  (4514, 4515, 44154), (4524, 4525, 44254), (4534, 4535, 44354), (4544, 4545, 44454), (4554, 4555, 44554), (4564, 4565, 44654), (4574, 4575, 44754), (4584, 4585, 44854),
  (4594, 4595, 44954), (4675, 4676, 45764), (4685, 4686, 45864), (4695, 4696, 45964), (4786, 4787, 46874), (4796, 4797, 46974), (4908, 4909, 48094), (4918, 4919, 48194),
  (4928, 4929, 48294), (4938, 4939, 48394), (4948, 4949, 48494), (9999, 10000, 19999)
]

private def memU (x : ℕ) : List ℕ → Bool
  | [] => false
  | u :: us => if x == u then true else if x < u then false else memU x us

private def countLtU (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us => if u < x then 1 + countLtU x us else 0

private def nextFreeU (fuel x : ℕ) : ℕ :=
  match fuel with
  | 0 => x
  | f + 1 => if memU x U412 then nextFreeU f (x + 1) else x

private def prevFreeU (fuel x : ℕ) : ℕ :=
  match fuel with
  | 0 => x
  | f + 1 => if memU x U412 then prevFreeU f (x - 1) else x

private def memH (x y c : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | t :: ts =>
    if t.1 == x && t.2.1 == y && t.2.2 == c then true
    else if x < t.1 then false
    else memH x y c ts

private def hasH (x y : ℕ) : List (ℕ × ℕ × ℕ) → Option ℕ
  | [] => none
  | t :: ts =>
    if t.1 == x && t.2.1 == y then some t.2.2
    else if x < t.1 then none
    else hasH x y ts

private def rankU (x : ℕ) : ℕ := x - countLtU x U412

private def isHitBool (x y c : ℕ) : Bool :=
  if x < 10 && y < 10 then decide (x < y ∧ c = y * 10 + x ∧ c ≤ 48511)
  else if 10 ≤ x && x < 100 && 10 ≤ y && y < 100 then
    decide (y < c ∧ c ≤ 48511 ∧ c = (y / 10) * 100 + rev2 x ∧ (y != rev2 y || rev2 x ≤ y))
  else if x == 99 && y == 100 then decide (c = 199)
  else if 100 ≤ x && x < 1000 && 100 ≤ y && y < 1000 then
    let c3 := rev3 x
    let c4 := (y / 100) * 1000 + rev3 x
    let c5 := ((y / 10) % 10) * 10000 + (y / 100) * 1000 + rev3 x
    let hit3 := decide (y % 10 = y / 100 ∧ y < c3 ∧ c3 ≤ 48511)
    let hit4 := decide (y % 10 = (y / 10) % 10 ∧ y < c4 ∧ c4 ≤ 48511)
    let hit5 := decide ((y / 10) % 10 ≠ 0 ∧ y < c5 ∧ c5 ≤ 48511)
    if hit3 then decide (c = c3)
    else if hit4 then decide (c = c4)
    else if hit5 then decide (c = c5)
    else false
  else if 1000 ≤ x && x < 10000 && 1000 ≤ y && y < 10000 then
    let c5 := (y / 1000) * 10000 + rev4 x
    decide ((y != rev4 y || rev4 x ≤ y) ∧ (y / 100) % 10 = y % 10 ∧ y < c5 ∧ c5 ≤ 48511 ∧ c = c5)
  else if x == 9999 && y == 10000 then decide (c = 19999)
  else false

private def isMissBool (x y : ℕ) : Bool :=
  if 100 ≤ x && x < 1000 && 100 ≤ y && y < 1000 then
    let c3 := rev3 x
    let c4 := (y / 100) * 1000 + rev3 x
    let c5 := ((y / 10) % 10) * 10000 + (y / 100) * 1000 + rev3 x
    decide (¬ (y % 10 = y / 100 ∧ y < c3 ∧ c3 ≤ 48511)) &&
    decide (¬ (y % 10 = (y / 10) % 10 ∧ y < c4 ∧ c4 ≤ 48511)) &&
    decide (¬ ((y / 10) % 10 ≠ 0 ∧ y < c5 ∧ c5 ≤ 48511))
  else if 1000 ≤ x && x < 10000 && 1000 ≤ y && y < 10000 then
    let c5 := (y / 1000) * 10000 + rev4 x
    decide (y ≠ rev4 y ∨ rev4 x ≤ y) &&
    decide ((y / 100) % 10 ≠ y % 10 ∨ c5 ≤ y ∨ 48511 < c5)
  else if 10000 ≤ x && x < 100000 && 10000 ≤ y && y < 100000 then
    decide (y ≠ rev5 y ∨ rev5 x ≤ y)
  else false

private lemma memU_iff (x : ℕ) : ∀ us : List ℕ, us.Pairwise (· < ·) → (memU x us = true ↔ x ∈ us)
  | [], _ => by simp [memU]
  | u :: us, hp => by
    rw [List.pairwise_cons] at hp
    simp only [memU, List.mem_cons]
    by_cases heq : x = u
    · simp [heq]
    · simp only [beq_iff_eq, heq, if_false, false_or]
      by_cases hlt : x < u
      · rw [if_pos hlt]
        simp only [Bool.false_eq_true, false_iff]
        intro hm; have := hp.1 x hm; omega
      · rw [if_neg hlt]; exact memU_iff x us hp.2

private lemma countLtU_eq (x : ℕ) : ∀ us : List ℕ, us.Pairwise (· < ·) →
    countLtU x us = (us.filter (fun u => decide (u < x))).length
  | [], _ => rfl
  | u :: us, hp => by
    rw [List.pairwise_cons] at hp
    simp only [countLtU, List.filter_cons]
    by_cases hlt : u < x
    · simp [hlt, countLtU_eq x us hp.2, add_comm]
    · simp only [if_neg hlt, decide_eq_false hlt, Bool.false_eq_true, if_false]
      symm; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro v hv; have := hp.1 v hv; simp; omega

private lemma memH_imp_mem : ∀ (x y c : ℕ) (ts : List (ℕ × ℕ × ℕ)),
    memH x y c ts = true → (x, y, c) ∈ ts
  | _, _, _, [], h => by simp [memH] at h
  | x, y, c, t :: ts, h => by
    simp only [memH] at h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      cases t; dsimp at h1; rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩; simp
    · exact List.mem_cons_of_mem _ (memH_imp_mem x y c ts h)

private lemma hasH_imp_mem : ∀ (x y c : ℕ) (ts : List (ℕ × ℕ × ℕ)),
    hasH x y ts = some c → (x, y, c) ∈ ts
  | _, _, _, [], h => by simp [hasH] at h
  | x, y, c, t :: ts, h => by
    simp only [hasH] at h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      simp only [Option.some.injEq] at h
      cases t; dsimp at h1; rcases h1 with ⟨rfl, rfl⟩; subst h; simp
    · exact List.mem_cons_of_mem _ (hasH_imp_mem x y c ts h)

private def isStrictSorted {α : Type} (lt : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lt a b && isStrictSorted lt (b :: rest)

private lemma pairwise_of_isStrictSorted {α : Type} (R : α → α → Prop)
    (htr : ∀ a b c, R a b → R b c → R a c) (lt : α → α → Bool)
    (hlt : ∀ a b, lt a b = true → R a b) :
    ∀ l : List α, isStrictSorted lt l = true → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true] at h
    have hab : R a b := hlt a b h.1
    have htail := pairwise_of_isStrictSorted R htr lt hlt (b :: rest) h.2
    rw [List.pairwise_cons] at htail ⊢
    exact ⟨fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hab
      · exact htr a b c hab (htail.1 c hc'), List.pairwise_cons.mpr htail⟩

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insNat x ys

private def insSortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (insSortNat xs)

private lemma insNat_perm (x : ℕ) : ∀ ys : List ℕ, (insNat x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insNat]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insNat_perm x ys)).trans (List.Perm.swap x y ys)

private lemma insSortNat_perm : ∀ xs : List ℕ, (insSortNat xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (insNat_perm x _).trans (List.Perm.cons x (insSortNat_perm xs))

private def beqListNat : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && beqListNat xs ys
  | _, _ => false

private lemma eq_of_beqListNat : ∀ l1 l2 : List ℕ, beqListNat l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [beqListNat, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, eq_of_beqListNat xs ys h.2]
  | [], _ :: _, h => by simp [beqListNat] at h
  | _ :: _, [], h => by simp [beqListNat] at h

private lemma u412_sorted : U412.Pairwise (· < ·) :=
  pairwise_of_isStrictSorted (· < ·) (fun _ _ _ h1 h2 => lt_trans h1 h2)
    (fun a b => Nat.blt a b) (fun _ _ h => by simpa [Nat.blt_eq] using h) U412 (by decide +kernel)

private lemma h412_sorted : H412.Pairwise (fun x y => x.1 < y.1) :=
  pairwise_of_isStrictSorted (fun x y => x.1 < y.1) (fun _ _ _ h1 h2 => lt_trans h1 h2)
    (fun x y => Nat.blt x.1 y.1) (fun _ _ h => by simpa [Nat.blt_eq] using h) H412 (by decide +kernel)

private lemma h412_vals_sorted : insSortNat (H412.map (fun t => t.2.2)) = U412 :=
  eq_of_beqListNat _ _ (by decide +kernel)

private lemma h412_vals_perm : (H412.map (fun t => t.2.2)).Perm U412 := by
  rw [← h412_vals_sorted]
  exact (insSortNat_perm _).symm

private lemma h412_vals_nodup : (H412.map (fun t => t.2.2)).Nodup :=
  h412_vals_perm.nodup_iff.mpr (u412_sorted.imp ne_of_lt)

private lemma h412_all_hit : H412.all (fun t => isHitBool t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private def dropLt (x cnt : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (cnt, [])
  | u :: us => if u < x then dropLt x (cnt + 1) us else (cnt, u :: us)

private def headIsFree (x : ℕ) : List ℕ → Bool
  | [] => true
  | u :: _ => x != u

private def nextFreeWalk (z : ℕ) : List ℕ → ℕ
  | [] => z
  | u :: us => if u < z then nextFreeWalk z us else if u == z then nextFreeWalk (z + 1) us else z

private def checkMetaWalk (cnt : ℕ) (us : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (x, y, c) :: ts =>
    let r := dropLt x cnt us
    decide (x < y ∧ y < c ∧ x ≤ 32631 ∧ c ≤ 48511 ∧ (x - r.1) % 2 = 0) &&
    headIsFree x r.2 &&
    (y == nextFreeWalk (x + 1) r.2) &&
    checkMetaWalk r.1 r.2 ts

private lemma dropLt_spec (x : ℕ) : ∀ (cnt : ℕ) (us : List ℕ),
    us.Pairwise (· < ·) →
    (∀ z, x ≤ z → (z ∈ us ↔ z ∈ U412)) →
    (∀ z, x ≤ z → cnt + countLtU z us = countLtU z U412) →
    (dropLt x cnt us).2.Pairwise (· < ·) ∧
    (dropLt x cnt us).1 = countLtU x U412 ∧
    (∀ z, x ≤ z → (z ∈ (dropLt x cnt us).2 ↔ z ∈ U412)) ∧
    (∀ z, x ≤ z → (dropLt x cnt us).1 + countLtU z (dropLt x cnt us).2 = countLtU z U412)
  | cnt, [], _, hmem, hcnt => by
    simp only [dropLt, List.Pairwise.nil, true_and]
    exact ⟨by simpa [countLtU] using hcnt x le_rfl, hmem, hcnt⟩
  | cnt, u :: us, hp, hmem, hcnt => by
    simp only [dropLt]
    rw [List.pairwise_cons] at hp
    by_cases hux : u < x
    · rw [if_pos hux]
      apply dropLt_spec x (cnt + 1) us hp.2
      · intro z hz
        rw [← hmem z hz, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => by omega) id⟩
      · intro z hz
        have hc := hcnt z hz
        simp only [countLtU, if_pos (by omega : u < z)] at hc
        omega
    · rw [if_neg hux]
      refine ⟨List.pairwise_cons.mpr hp, ?_, hmem, hcnt⟩
      have hc := hcnt x le_rfl
      simp only [countLtU, if_neg hux] at hc
      omega

private lemma headIsFree_spec (x : ℕ) (us : List ℕ) (hp : us.Pairwise (· < ·))
    (hge : ∀ u ∈ us, x ≤ u) (hmem : ∀ z, x ≤ z → (z ∈ us ↔ z ∈ U412)) :
    headIsFree x us = true → x ∉ U412 := by
  intro h hx
  have hxu : x ∈ us := (hmem x le_rfl).mpr hx
  cases us with
  | nil => simp at hxu
  | cons u us' =>
    simp only [headIsFree, bne_iff_ne] at h
    rcases List.mem_cons.mp hxu with rfl | hrest
    · exact h rfl
    · have h1 := (List.pairwise_cons.mp hp).1 x hrest
      have h2 := hge u (by simp)
      omega

private lemma dropLt_ge (x : ℕ) : ∀ (cnt : ℕ) (us : List ℕ), us.Pairwise (· < ·) →
    ∀ u ∈ (dropLt x cnt us).2, x ≤ u
  | _, [], _, u, hu => by simp [dropLt] at hu
  | cnt, a :: as, hp, u, hu => by
    rw [List.pairwise_cons] at hp
    simp only [dropLt] at hu
    by_cases hax : a < x
    · rw [if_pos hax] at hu; exact dropLt_ge x (cnt + 1) as hp.2 u hu
    · rw [if_neg hax] at hu
      rcases List.mem_cons.mp hu with rfl | hrest
      · omega
      · have := hp.1 u hrest; omega

private lemma nextFreeWalk_spec : ∀ (z : ℕ) (us : List ℕ),
    us.Pairwise (· < ·) → (∀ w, z ≤ w → (w ∈ us ↔ w ∈ U412)) →
    z ≤ nextFreeWalk z us ∧ nextFreeWalk z us ∉ U412 ∧
    ∀ w, z ≤ w → w < nextFreeWalk z us → w ∈ U412
  | z, [], _, hmem => by
    simp only [nextFreeWalk]
    exact ⟨le_rfl, fun h => by simpa using (hmem z le_rfl).mpr h, fun _ h1 h2 => by omega⟩
  | z, u :: us, hp, hmem => by
    rw [List.pairwise_cons] at hp
    simp only [nextFreeWalk]
    by_cases huz : u < z
    · rw [if_pos huz]
      apply nextFreeWalk_spec z us hp.2
      intro w hw; rw [← hmem w hw, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => by omega) id⟩
    · rw [if_neg huz]
      by_cases heq : u = z
      · subst heq; rw [if_pos (by simp)]
        have ⟨h1, h2, h3⟩ := nextFreeWalk_spec (u + 1) us hp.2 (fun w hw => by
          rw [← hmem w (by omega), List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => by omega) id⟩)
        refine ⟨by omega, h2, fun w hw1 hw2 => ?_⟩
        by_cases hwu : w = u
        · rw [hwu]; exact (hmem u le_rfl).mp (by simp)
        · exact h3 w (by omega) hw2
      · rw [if_neg (by simp [heq])]
        refine ⟨le_rfl, fun hz => ?_, fun _ h1 h2 => by omega⟩
        rcases List.mem_cons.mp ((hmem z le_rfl).mpr hz) with h | h
        · exact heq h.symm
        · have := hp.1 z h; omega

private lemma checkMetaWalk_sound : ∀ (ts : List (ℕ × ℕ × ℕ)) (cnt : ℕ) (us : List ℕ),
    ts.Pairwise (fun a b => a.1 < b.1) →
    us.Pairwise (· < ·) →
    (∀ z, ∀ t ∈ ts, t.1 ≤ z → (z ∈ us ↔ z ∈ U412)) →
    (∀ z, ∀ t ∈ ts, t.1 ≤ z → cnt + countLtU z us = countLtU z U412) →
    checkMetaWalk cnt us ts = true →
    ∀ t ∈ ts,
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ≤ 32631 ∧ t.2.2 ≤ 48511 ∧
      t.1 ∉ U412 ∧ t.2.1 ∉ U412 ∧ rankU t.1 % 2 = 0 ∧
      (∀ w, t.1 + 1 ≤ w → w < t.2.1 → w ∈ U412)
  | [], _, _, _, _, _, _, _, _, ht => by simp at ht
  | (x, y, c) :: ts, cnt, us, hts, hus, hmem, hcnt, hok, t, ht => by
    rw [List.pairwise_cons] at hts
    simp only [checkMetaWalk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hxy, hyc, hxle, hcle, hrank⟩, hfx⟩, hyw⟩, hrest⟩
    obtain ⟨hus'_pw, hcnt_eq, hmem', hcnt'⟩ := dropLt_spec x cnt us hus
      (fun z hz => hmem z (x, y, c) (by simp) hz)
      (fun z hz => hcnt z (x, y, c) (by simp) hz)
    rcases List.mem_cons.mp ht with rfl | ht'
    · have hx_free : x ∉ U412 :=
        headIsFree_spec x _ hus'_pw (dropLt_ge x cnt us hus) hmem' hfx
      have ⟨_, hy_free, hmid⟩ := nextFreeWalk_spec (x + 1) _ hus'_pw (fun w hw => hmem' w (by omega))
      have hrank' : rankU x % 2 = 0 := by unfold rankU; rw [← hcnt_eq]; exact hrank
      rw [← hyw] at hy_free hmid
      exact ⟨hxy, hyc, hxle, hcle, hx_free, hy_free, hrank', hmid⟩
    · exact checkMetaWalk_sound ts (dropLt x cnt us).1 (dropLt x cnt us).2 hts.2 hus'_pw
        (fun z t0 ht0 hz => hmem' z (by have := hts.1 t0 ht0; omega))
        (fun z t0 ht0 hz => hcnt' z (by have := hts.1 t0 ht0; omega))
        hrest t ht'

private lemma h412_meta_walk : checkMetaWalk 0 U412 H412 = true := by decide +kernel

private lemma endpoint_check :
    decide (countLtU 32631 U412 = 291) &&
    !memU 32631 U412 && memU 32632 U412 && memU 32633 U412 && !memU 32634 U412 = true := by
  decide +kernel

private def checkSmall_0_100 : Bool :=
  (List.range 100).all (fun x =>
    if !memU x U412 && (rankU x % 2 == 0) then
      let y := nextFreeU 20 (x + 1)
      (hasH x y H412).isSome
    else true)

private def dropLtH (x : ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | t :: ts => if t.1 < x then dropLtH x ts else t :: ts

private def headHasH (x y : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | t :: _ => (t.1 == x) && (t.2.1 == y)

private def headIsH (x y c : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | t :: _ => (t.1 == x) && (t.2.1 == y) && (t.2.2 == c)

private lemma dropLtH_spec (x : ℕ) : ∀ ts : List (ℕ × ℕ × ℕ),
    ts.Pairwise (fun a b => a.1 < b.1) →
    (dropLtH x ts).Pairwise (fun a b => a.1 < b.1) ∧
    (∀ t, t ∈ dropLtH x ts ↔ t ∈ ts ∧ x ≤ t.1)
  | [], _ => by simp [dropLtH]
  | a :: as, hp => by
    rw [List.pairwise_cons] at hp
    simp only [dropLtH]
    by_cases hax : a.1 < x
    · rw [if_pos hax]
      obtain ⟨hpw, hm⟩ := dropLtH_spec x as hp.2
      refine ⟨hpw, fun t => ?_⟩
      rw [hm t, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ => h1.elim (fun he => by subst he; omega) (fun hh => ⟨hh, h2⟩)⟩
    · rw [if_neg hax]
      refine ⟨List.pairwise_cons.mpr hp, fun t => ?_⟩
      constructor
      · intro ht; refine ⟨ht, ?_⟩
        rcases List.mem_cons.mp ht with rfl | hrest
        · omega
        · have := hp.1 t hrest; omega
      · exact fun ⟨h, _⟩ => h

private def checkSmallWalk (x fuel cnt : ℕ) (us : List ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  match fuel with
  | 0 => true
  | f + 1 =>
    let r := dropLt x cnt us
    let ts' := dropLtH x ts
    let ok :=
      if headIsFree x r.2 && ((x - r.1) % 2 == 0) then
        let y := nextFreeWalk (x + 1) r.2
        headHasH x y ts' || isMissBool x y
      else true
    ok && checkSmallWalk (x + 1) f r.1 r.2 (dropLtH (x + 1) ts')

private lemma checkSmallWalk_sound : ∀ (fuel x cnt : ℕ) (us : List ℕ) (ts : List (ℕ × ℕ × ℕ)),
    us.Pairwise (· < ·) →
    ts.Pairwise (fun a b => a.1 < b.1) →
    (∀ z, x ≤ z → (z ∈ us ↔ z ∈ U412)) →
    (∀ z, x ≤ z → cnt + countLtU z us = countLtU z U412) →
    (∀ t, t ∈ ts ↔ t ∈ H412 ∧ x ≤ t.1) →
    checkSmallWalk x fuel cnt us ts = true →
    ∀ w, x ≤ w → w < x + fuel → w ∉ U412 → rankU w % 2 = 0 →
      ∀ y, w < y → (∀ z, w < z → z < y → z ∈ U412) → y ∉ U412 →
        (∃ c, (w, y, c) ∈ H412) ∨ isMissBool w y = true
  | 0, x, _, _, _, _, _, _, _, _, _, w, h1, h2, _, _, _, _, _, _ => by omega
  | f + 1, x, cnt, us, ts, hus, hts, hmem, hcnt, htm, hok, w, hw1, hw2, hwU, hrank, y, hwy, hmid, hyU => by
    simp only [checkSmallWalk, Bool.and_eq_true] at hok
    obtain ⟨hus'_pw, hcnt_eq, hmem', hcnt'⟩ := dropLt_spec x cnt us hus
      (fun z hz => hmem z hz) (fun z hz => hcnt z hz)
    obtain ⟨hts'_pw, htm'⟩ := dropLtH_spec x ts hts
    by_cases hwx : w = x
    · subst hwx
      have hfree_b : headIsFree w (dropLt w cnt us).2 = true := by
        cases hlist : (dropLt w cnt us).2 with
        | nil => rfl
        | cons u us' =>
          simp only [headIsFree, bne_iff_ne]
          intro he; subst he
          exact hwU ((hmem' w le_rfl).mp (by rw [hlist]; simp))
      have hrank_b : ((w - (dropLt w cnt us).1) % 2 == 0) = true := by
        simp only [beq_iff_eq]; unfold rankU at hrank; rw [hcnt_eq]; exact hrank
      have h1 := hok.1
      rw [hfree_b, hrank_b] at h1
      simp only [and_self, if_true, Bool.or_eq_true] at h1
      have hy_eq : nextFreeWalk (w + 1) (dropLt w cnt us).2 = y := by
        obtain ⟨h1', h2', h3'⟩ := nextFreeWalk_spec (w + 1) (dropLt w cnt us).2 hus'_pw
          (fun z hz => hmem' z (by omega))
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact h2' (hmid _ (by omega) hlt)
        · exact hyU (h3' y (by omega) hgt)
      rw [hy_eq] at h1
      rcases h1 with hh | hm
      · left
        cases htl : dropLtH w ts with
        | nil => rw [htl] at hh; simp [headHasH] at hh
        | cons t0 ts0 =>
          rw [htl] at hh
          simp only [headHasH, Bool.and_eq_true, beq_iff_eq] at hh
          have hmem0 : t0 ∈ H412 := (htm t0).mp ((htm' t0).mp (by rw [htl]; simp)).1 |>.1
          refine ⟨t0.2.2, ?_⟩
          rcases t0 with ⟨a, b, c⟩; dsimp at hh; rcases hh with ⟨rfl, rfl⟩; exact hmem0
      · exact Or.inr hm
    · obtain ⟨hts''_pw, htm''⟩ := dropLtH_spec (x + 1) (dropLtH x ts) hts'_pw
      exact checkSmallWalk_sound f (x + 1) (dropLt x cnt us).1 (dropLt x cnt us).2 (dropLtH (x + 1) (dropLtH x ts))
        hus'_pw hts''_pw (fun z hz => hmem' z (by omega)) (fun z hz => hcnt' z (by omega))
        (fun t => by
          rw [htm'' t, htm' t, htm t]
          exact ⟨fun ⟨⟨⟨ht1, _⟩, _⟩, ht4⟩ => ⟨ht1, ht4⟩, fun ⟨ht1, ht2⟩ => ⟨⟨⟨ht1, by omega⟩, by omega⟩, ht2⟩⟩)
        hok.2 w (by omega) (by omega) hwU hrank y hwy hmid hyU

private def lo44List : List ℕ :=
  (List.range 4).flatMap (fun qi =>
    (List.range 10).flatMap (fun r =>
      (List.range 10).map (fun m => 1000 * (qi + 1) + 100 * r + 10 * m + r - 1)))

private def checkLo44Walk (cnt : ℕ) (us : List ℕ) (ts : List (ℕ × ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    let r := dropLt x cnt us
    let y := x + 1
    let ry := dropLt y r.1 r.2
    let ts' := dropLtH x ts
    let ok :=
      if decide (1000 ≤ x) && headIsFree x r.2 && headIsFree y ry.2 && ((x - r.1) % 2 == 0) then
        let q := y / 1000
        let c := q * 10000 + rev4 x
        headIsH x y c ts' || decide (48511 < c)
      else true
    ok && checkLo44Walk r.1 r.2 ts' xs

private lemma checkLo44Walk_sound : ∀ (xs : List ℕ) (cnt : ℕ) (us : List ℕ) (ts : List (ℕ × ℕ × ℕ)),
    xs.Pairwise (· < ·) →
    us.Pairwise (· < ·) →
    ts.Pairwise (fun a b => a.1 < b.1) →
    (∀ z, ∀ x ∈ xs, x ≤ z → (z ∈ us ↔ z ∈ U412)) →
    (∀ z, ∀ x ∈ xs, x ≤ z → cnt + countLtU z us = countLtU z U412) →
    (∀ t, ∀ x ∈ xs, (t ∈ ts ↔ t ∈ H412 ∧ x ≤ t.1) ∨ (t ∈ ts → t ∈ H412)) →
    (∀ x ∈ xs, ∀ t ∈ H412, x ≤ t.1 → t ∈ ts) →
    checkLo44Walk cnt us ts xs = true →
    ∀ x ∈ xs, 1000 ≤ x → x ∉ U412 → x + 1 ∉ U412 → rankU x % 2 = 0 →
      ((x, x + 1, ((x + 1) / 1000) * 10000 + rev4 x) ∈ H412) ∨
      48511 < ((x + 1) / 1000) * 10000 + rev4 x
  | [], _, _, _, _, _, _, _, _, _, _, _, x, hx, _, _, _, _ => by simp at hx
  | x0 :: xs, cnt, us, ts, hxs, hus, hts, hmem, hcnt, htm_sub, htm_sup, hok, x, hx, h1k, hxU, hyU, hrank => by
    rw [List.pairwise_cons] at hxs
    simp only [checkLo44Walk, Bool.and_eq_true] at hok
    obtain ⟨hus'_pw, hcnt_eq, hmem', hcnt'⟩ := dropLt_spec x0 cnt us hus
      (fun z hz => hmem z x0 (by simp) hz) (fun z hz => hcnt z x0 (by simp) hz)
    obtain ⟨hts'_pw, htm'⟩ := dropLtH_spec x0 ts hts
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hfx : headIsFree x (dropLt x cnt us).2 = true := by
        cases hlist : (dropLt x cnt us).2 with
        | nil => rfl
        | cons u _ =>
          simp only [headIsFree, bne_iff_ne]; intro he; subst he
          exact hxU ((hmem' x le_rfl).mp (by rw [hlist]; simp))
      have hfy : headIsFree (x + 1) (dropLt (x + 1) (dropLt x cnt us).1 (dropLt x cnt us).2).2 = true := by
        have ⟨_, _, hmy, _⟩ := dropLt_spec (x + 1) (dropLt x cnt us).1 (dropLt x cnt us).2 hus'_pw
          (fun z hz => hmem' z (by omega)) (fun z hz => hcnt' z (by omega))
        cases hlist : (dropLt (x + 1) (dropLt x cnt us).1 (dropLt x cnt us).2).2 with
        | nil => rfl
        | cons u _ =>
          simp only [headIsFree, bne_iff_ne]; intro he; subst he
          exact hyU ((hmy (x + 1) le_rfl).mp (by rw [hlist]; simp))
      have hrb : ((x - (dropLt x cnt us).1) % 2 == 0) = true := by
        simp only [beq_iff_eq]; unfold rankU at hrank; rw [hcnt_eq]; exact hrank
      have h1 := hok.1
      rw [show decide (1000 ≤ x) = true by simp [h1k], hfx, hfy, hrb] at h1
      simp only [and_self, if_true, Bool.or_eq_true, decide_eq_true_eq] at h1
      rcases h1 with hh | hbig
      · left
        cases htl : dropLtH x ts with
        | nil => rw [htl] at hh; simp [headIsH] at hh
        | cons t0 _ =>
          rw [htl] at hh
          simp only [headIsH, Bool.and_eq_true, beq_iff_eq] at hh
          have ht0_ts : t0 ∈ ts := ((htm' t0).mp (by rw [htl]; simp)).1
          have ht0_H : t0 ∈ H412 := by
            rcases htm_sub t0 x (by simp) with h | h
            · exact (h.mp ht0_ts).1
            · exact h ht0_ts
          rcases t0 with ⟨a, b, c⟩; dsimp at hh; rcases hh with ⟨⟨rfl, rfl⟩, rfl⟩; exact ht0_H
      · exact Or.inr hbig
    · exact checkLo44Walk_sound xs (dropLt x0 cnt us).1 (dropLt x0 cnt us).2 (dropLtH x0 ts)
        hxs.2 hus'_pw hts'_pw
        (fun z x1 hx1 hz => hmem' z (by have := hxs.1 x1 hx1; omega))
        (fun z x1 hx1 hz => hcnt' z (by have := hxs.1 x1 hx1; omega))
        (fun t x1 hx1 => Or.inr (fun ht => by
          have ht' := ((htm' t).mp ht).1
          rcases htm_sub t x1 (List.mem_cons_of_mem x0 hx1) with h | h
          · exact (h.mp ht').1
          · exact h ht'))
        (fun x1 hx1 t ht hle => (htm' t).mpr ⟨htm_sup x1 (by simp [hx1]) t ht hle, by have := hxs.1 x1 hx1; omega⟩)
        hok.2 x hx' h1k hxU hyU hrank

private def checkNonconsWalk (lastFree lastRank prevU cnt : ℕ) : List ℕ → Bool
  | [] => true
  | u :: us =>
    let isCons := (u == prevU + 1) && (cnt != 0)
    let x := if isCons then lastFree else u - 1
    let rx := if isCons then lastRank else u - 1 - cnt
    let y := nextFreeWalk (u + 1) us
    let ok :=
      if decide (1000 ≤ u ∧ u ≤ 32634 ∧ 1000 ≤ x ∧ rx % 2 = 0) then isMissBool x y
      else true
    ok && checkNonconsWalk x rx u (cnt + 1) us

private lemma checkNonconsWalk_sound : ∀ (us : List ℕ) (lastFree lastRank prevU cnt : ℕ),
    us.Pairwise (· < ·) →
    (∀ z, z ∈ us ↔ z ∈ U412 ∧ (cnt = 0 ∨ prevU < z)) →
    (∀ z, (cnt = 0 ∨ prevU < z) → (∀ u ∈ us, z ≤ u) → countLtU z U412 = cnt) →
    (cnt ≠ 0 → prevU ∈ U412 ∧ lastFree < prevU ∧ lastFree ∉ U412 ∧
      lastRank = rankU lastFree ∧ ∀ z, lastFree < z → z ≤ prevU → z ∈ U412) →
    checkNonconsWalk lastFree lastRank prevU cnt us = true →
    (0 ∉ U412) →
    ∀ u ∈ us, 1000 ≤ u → u ≤ 32634 →
      ∀ x y, x < u → u < y → x ∉ U412 → y ∉ U412 →
        (∀ z, x < z → z < y → z ∈ U412) → 1000 ≤ x → rankU x % 2 = 0 →
        isMissBool x y = true
  | [], _, _, _, _, _, _, _, _, _, _, u, hu, _, _, _, _, _, _, _, _, _, _, _ => by simp at hu
  | u0 :: us, lf, lr, pu, cnt, hpw, hmem, hcnt, hlf, hok, h0U, u, hu, h1k, h32k, x, y, hxu, huy, hxU, hyU, hmid, hx1k, hrx => by
    rw [List.pairwise_cons] at hpw
    have hu0_pos : 1 ≤ u0 := by
      by_contra h0; push Not at h0
      have : u0 = 0 := by omega
      subst this; exact h0U ((hmem 0).mp (by simp)).1
    have hu0_mem : u0 ∈ U412 ∧ (cnt = 0 ∨ pu < u0) := (hmem u0).mp (by simp)
    have hstep_gen : ∀ (x0 rx0 : ℕ),
        x0 = (if (u0 == pu + 1) && (cnt != 0) then lf else u0 - 1) →
        rx0 = (if (u0 == pu + 1) && (cnt != 0) then lr else u0 - 1 - cnt) →
        (if decide (1000 ≤ u0 ∧ u0 ≤ 32634 ∧ 1000 ≤ x0 ∧ rx0 % 2 = 0) then isMissBool x0 (nextFreeWalk (u0 + 1) us) else true) = true →
        checkNonconsWalk x0 rx0 u0 (cnt + 1) us = true →
        isMissBool x y = true := by
      intro x0 rx0 hx0 hrx0 hok1 hok2
      have hstep_lf : u0 ∈ U412 ∧ x0 < u0 ∧ x0 ∉ U412 ∧ rx0 = rankU x0 ∧
          ∀ z, x0 < z → z ≤ u0 → z ∈ U412 := by
        cases hcons : (u0 == pu + 1) && (cnt != 0)
        · simp only [hcons, Bool.false_eq_true, if_false] at hx0 hrx0
          subst hx0 hrx0
          have hlt_all : ∀ v ∈ u0 :: us, u0 - 1 ≤ v := fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · have := hpw.1 v hv'; omega
          have hlt_strict : ∀ v ∈ u0 :: us, u0 - 1 < v := fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · have := hpw.1 v hv'; omega
          have hcond : cnt = 0 ∨ pu < u0 - 1 := by
            by_cases h0 : cnt = 0
            · exact Or.inl h0
            · right
              have hne : u0 ≠ pu + 1 := fun he => by
                have : ((u0 == pu + 1) && (cnt != 0)) = true := by simp [he, h0]
                rw [hcons] at this; exact Bool.false_ne_true this
              have := hu0_mem.2.resolve_left h0; omega
          have hcnt0 : countLtU (u0 - 1) U412 = cnt := hcnt (u0 - 1) hcond hlt_all
          have hfree0 : u0 - 1 ∉ U412 := fun hm => by
            have := hlt_strict (u0 - 1) ((hmem (u0 - 1)).mpr ⟨hm, hcond⟩); omega
          refine ⟨hu0_mem.1, by omega, hfree0, by unfold rankU; rw [hcnt0], fun z hz1 hz2 => ?_⟩
          have : z = u0 := by omega
          rw [this]; exact hu0_mem.1
        · simp only [hcons, if_true] at hx0 hrx0
          subst hx0 hrx0
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcons
          obtain ⟨_, hlf_lt, hlf_free, hlr_eq, hlf_mid⟩ := hlf hcons.2
          refine ⟨hu0_mem.1, by omega, hlf_free, hlr_eq, fun z hz1 hz2 => ?_⟩
          by_cases hze : z = u0
          · rw [hze]; exact hu0_mem.1
          · exact hlf_mid z hz1 (by omega)
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hx_eq : x0 = x := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hxU (hstep_lf.2.2.2.2 x hlt hxu.le)
          · exact hstep_lf.2.2.1 (hmid x0 hgt (by omega))
        have hy_eq : nextFreeWalk (u + 1) us = y := by
          have ⟨_, hy'_free, hy'_mid⟩ := nextFreeWalk_spec (u + 1) us hpw.2 (fun w hw => by
            constructor
            · intro hws; exact ((hmem w).mp (List.mem_cons_of_mem u hws)).1
            · intro hU
              have hcond : cnt = 0 ∨ pu < w := hu0_mem.2.elim Or.inl (fun h => Or.inr (by omega))
              exact (List.mem_cons.mp ((hmem w).mpr ⟨hU, hcond⟩)).resolve_left (by omega))
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hy'_free (hmid _ (by omega) hlt)
          · exact hyU (hy'_mid y (by omega) hgt)
        rw [hx_eq, hy_eq] at hok1
        have hrx0 : rx0 % 2 = 0 := by rwa [hstep_lf.2.2.2.1, hx_eq]
        simpa only [h1k, h32k, hx1k, hrx0, and_self, decide_true, if_true] using hok1
      · exact checkNonconsWalk_sound us x0 rx0 u0 (cnt + 1) hpw.2
          (fun z => by
            constructor
            · intro hz; exact ⟨((hmem z).mp (List.mem_cons_of_mem u0 hz)).1, Or.inr (hpw.1 z hz)⟩
            · rintro ⟨hU, h0 | hgt⟩
              · omega
              · exact (List.mem_cons.mp ((hmem z).mpr ⟨hU, hu0_mem.2.elim Or.inl (fun h => Or.inr (by omega))⟩)).resolve_left (by omega))
          (fun z hcond hlt => by
            have hz_gt : u0 < z := hcond.resolve_left (by omega)
            have hcnt_u0 : countLtU u0 U412 = cnt :=
              hcnt u0 hu0_mem.2 (fun v hv => by
                rcases List.mem_cons.mp hv with rfl | hv'
                · exact le_rfl
                · exact (hpw.1 v hv').le)
            have hnd1 : (U412.filter (fun v => decide (v < z))).Nodup := (u412_sorted.imp ne_of_lt).filter _
            have hnd2 : (U412.filter (fun v => decide (v < u0))).Nodup := (u412_sorted.imp ne_of_lt).filter _
            rw [countLtU_eq z U412 u412_sorted, ← List.toFinset_card_of_nodup hnd1]
            rw [countLtU_eq u0 U412 u412_sorted, ← List.toFinset_card_of_nodup hnd2] at hcnt_u0
            have hset : (U412.filter (fun v => decide (v < z))).toFinset =
                insert u0 (U412.filter (fun v => decide (v < u0))).toFinset := by
              ext v; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_insert]
              constructor
              · rintro ⟨hv, hlv⟩
                by_cases hvu : v < u0
                · exact Or.inr ⟨hv, hvu⟩
                · by_cases he : v = u0
                  · exact Or.inl he
                  · exfalso
                    have hvm := (hmem v).mpr ⟨hv, hu0_mem.2.elim Or.inl (fun h => Or.inr (by omega))⟩
                    have hvs : v ∈ us := (List.mem_cons.mp hvm).resolve_left he
                    have := hlt v hvs; omega
              · rintro (rfl | ⟨hv, hlv⟩)
                · exact ⟨hu0_mem.1, hz_gt⟩
                · exact ⟨hv, by omega⟩
            rw [hset, Finset.card_insert_of_notMem (by simp), hcnt_u0])
          (fun _ => hstep_lf) hok2 h0U u hu' h1k h32k x y hxu huy hxU hyU hmid hx1k hrx
    simp only [checkNonconsWalk, Bool.and_eq_true] at hok
    exact hstep_gen _ _ rfl rfl (by simpa [Bool.and_eq_true] using hok.1) (by simpa [Bool.and_eq_true] using hok.2)

private lemma ok_0_100 : checkSmall_0_100 = true := by decide +kernel
private lemma ok_100_1000 : checkSmallWalk 100 900 0 U412 (dropLtH 100 H412) = true := by decide +kernel
private lemma lo44List_sorted : lo44List.Pairwise (· < ·) :=
  pairwise_of_isStrictSorted (· < ·) (fun _ _ _ h1 h2 => lt_trans h1 h2)
    Nat.blt (fun _ _ h => by simpa [Nat.blt_eq] using h) lo44List (by decide +kernel)
private lemma ok_lo44_400 : checkLo44Walk 0 U412 H412 lo44List = true := by decide +kernel
private lemma ok_nonconsU : checkNonconsWalk 0 0 0 0 U412 = true := by decide +kernel

private lemma isHitBool_sound (x y c : ℕ) (h : isHitBool x y c = true) :
    y < c ∧ c ≤ 48511 ∧ IsTriplePal x y c ∧ ∀ c', y < c' → c' < c → ¬ IsTriplePal x y c' := by
  unfold isHitBool at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h h1
    rcases h with ⟨hxy, hc, hcl⟩
    refine ⟨by omega, hcl, ?_, ?_⟩
    · exact (pal_11_char x y c h1.1 h1.2 hxy (by omega) (by omega)).mpr hc
    · intro c' hlt1 hlt2 hp
      have := (pal_11_char x y c' h1.1 h1.2 hxy hlt1 (by omega)).mp hp
      omega
  · simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq] at h h2
    rcases h with ⟨hyc, hcl, hc, hno4⟩
    refine ⟨hyc, hcl, (pal_22_char x y c h2.1.1.1 h2.1.1.2 h2.1.2 h2.2 hyc (by omega)).mpr (Or.inr hc), ?_⟩
    intro c' hlt1 hlt2 hp
    have hor := (pal_22_char x y c' h2.1.1.1 h2.1.1.2 h2.1.2 h2.2 hlt1 (by omega)).mp hp
    rcases hor with ⟨hy, hcr⟩ | hce
    · rcases hno4 with hne | hle
      · exact hne hy
      · omega
    · omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h h3
    rcases h3 with ⟨rfl, rfl⟩; subst h
    refine ⟨by omega, by omega, (pal_99_100 199 (by omega) (by omega)).mpr rfl, ?_⟩
    intro c' hlt1 hlt2 hp
    have := (pal_99_100 c' hlt1 (by omega)).mp hp; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4 h
    rcases h4 with ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
    have hc3_iff := fun c' hlt1 hlt2 => pal_33_char x y c' hx1 hx2 hy1 hy2 hlt1 hlt2
    split_ifs at h with g3 g4 g5
    · simp only [decide_eq_true_eq] at g3 h
      subst h
      refine ⟨g3.2.1, g3.2.2, (hc3_iff _ g3.2.1 g3.2.2).mpr (Or.inl ⟨g3.1, rfl⟩), ?_⟩
      intro c' hlt1 hlt2 hp
      rcases (hc3_iff c' hlt1 (by omega)).mp hp with ⟨_, hc'⟩ | ⟨_, hc'⟩ | ⟨h0, hc'⟩
      · omega
      · have : rev3 x < 1000 := by unfold rev3; omega
        have : c' = (y / 100) * 1000 + rev3 x := hc'
        have : 1000 ≤ (y / 100) * 1000 + rev3 x := by omega
        omega
      · have : rev3 x < 1000 := by unfold rev3; omega
        have : 10000 ≤ ((y / 10) % 10) * 10000 + (y / 100) * 1000 + rev3 x := by omega
        omega
    · simp only [decide_eq_true_eq] at g3 g4 h
      subst h
      refine ⟨g4.2.1, g4.2.2, (hc3_iff _ g4.2.1 g4.2.2).mpr (Or.inr (Or.inl ⟨g4.1, rfl⟩)), ?_⟩
      intro c' hlt1 hlt2 hp
      rcases (hc3_iff c' hlt1 (by omega)).mp hp with ⟨h0, hc'⟩ | ⟨_, hc'⟩ | ⟨h0, hc'⟩
      · exact g3 ⟨h0, hc' ▸ hlt1, by omega⟩
      · omega
      · have : rev3 x < 1000 := by unfold rev3; omega
        have : (y / 100) * 1000 + rev3 x < 10000 := by omega
        have : 10000 ≤ ((y / 10) % 10) * 10000 + (y / 100) * 1000 + rev3 x := by omega
        omega
    · simp only [decide_eq_true_eq] at g3 g4 g5 h
      subst h
      refine ⟨g5.2.1, g5.2.2, (hc3_iff _ g5.2.1 g5.2.2).mpr (Or.inr (Or.inr ⟨g5.1, rfl⟩)), ?_⟩
      intro c' hlt1 hlt2 hp
      rcases (hc3_iff c' hlt1 (by omega)).mp hp with ⟨h0, hc'⟩ | ⟨h0, hc'⟩ | ⟨_, hc'⟩
      · exact g3 ⟨h0, hc' ▸ hlt1, by omega⟩
      · exact g4 ⟨h0, hc' ▸ hlt1, by omega⟩
      · omega
  · simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq] at h5 h
    rcases h5 with ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
    rcases h with ⟨hno4, hmod, hyc, hcl, hc⟩
    subst hc
    refine ⟨hyc, hcl, (pal_44_char x y _ hx1 hx2 hy1 hy2 hyc hcl).mpr (Or.inr ⟨hmod, rfl⟩), ?_⟩
    intro c' hlt1 hlt2 hp
    rcases (pal_44_char x y c' hx1 hx2 hy1 hy2 hlt1 (by omega)).mp hp with ⟨hy, hcr⟩ | ⟨_, hce⟩
    · rcases hno4 with hne | hle
      · exact hne hy
      · omega
    · omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h6 h
    rcases h6 with ⟨rfl, rfl⟩; subst h
    refine ⟨by omega, by omega, (pal_9999_10000 19999 (by omega) (by omega)).mpr rfl, ?_⟩
    intro c' hlt1 hlt2 hp
    have := (pal_9999_10000 c' hlt1 (by omega)).mp hp; omega

private lemma isMissBool_sound (x y : ℕ) (h : isMissBool x y = true) :
    ∀ c', y < c' → c' ≤ 48511 → ¬ IsTriplePal x y c' := by
  unfold isMissBool at h
  intro c' h1 h2 hp
  split_ifs at h with g1 g2 g3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at g1 h
    rcases g1 with ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
    rcases (pal_33_char x y c' hx1 hx2 hy1 hy2 h1 h2).mp hp with ⟨hy, hc⟩ | ⟨hy, hc⟩ | ⟨hy, hc⟩
    · exact h.1.1 ⟨hy, hc ▸ h1, hc ▸ h2⟩
    · exact h.1.2 ⟨hy, hc ▸ h1, hc ▸ h2⟩
    · exact h.2 ⟨hy, hc ▸ h1, hc ▸ h2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at g2 h
    rcases g2 with ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
    rcases (pal_44_char x y c' hx1 hx2 hy1 hy2 h1 h2).mp hp with ⟨hy, hc⟩ | ⟨hy, hc⟩
    · rcases h.1 with hne | hle
      · exact hne hy
      · omega
    · rcases h.2 with hne | hle | hgt
      · exact hne hy
      · omega
      · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at g3 h
    rcases g3 with ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
    rcases (pal_55_char x y c' hx1 hx2 hy1 hy2 h1 h2).mp hp with ⟨hy, hc⟩
    rcases h with hne | hle
    · exact hne hy
    · omega

private lemma nextFreeU_spec (fuel x y : ℕ) (hy : nextFreeU fuel x = y)
    (hy_free : y ∉ U412) :
    x ≤ y ∧ y ∉ U412 ∧ ∀ z, x ≤ z → z < y → z ∈ U412 := by
  induction fuel generalizing x with
  | zero =>
    simp only [nextFreeU] at hy; subst hy
    exact ⟨le_rfl, hy_free, fun z h1 h2 => by omega⟩
  | succ f ih =>
    simp only [nextFreeU] at hy
    by_cases hm : memU x U412 = true
    · rw [if_pos hm] at hy
      obtain ⟨h1, h2, h3⟩ := ih (x + 1) hy
      refine ⟨by omega, h2, fun z hz1 hz2 => ?_⟩
      by_cases he : z = x
      · subst he; exact (memU_iff z U412 u412_sorted).mp hm
      · exact h3 z (by omega) hz2
    · rw [if_neg hm] at hy; subst hy
      exact ⟨le_rfl, hy_free, fun z h1 h2 => by omega⟩

private lemma nextFreeU_eq_of (fuel x y : ℕ) (h1 : x ≤ y) (h2 : y < x + fuel)
    (hy : y ∉ U412) (hmid : ∀ z, x ≤ z → z < y → z ∈ U412) :
    nextFreeU fuel x = y := by
  induction fuel generalizing x with
  | zero => omega
  | succ f ih =>
    simp only [nextFreeU]
    by_cases he : x = y
    · subst he
      have : memU x U412 ≠ true := mt (memU_iff x U412 u412_sorted).mp hy
      simp [Bool.eq_false_iff.mpr this]
    · have hm : memU x U412 = true := (memU_iff x U412 u412_sorted).mpr (hmid x le_rfl (by omega))
      rw [if_pos hm]
      exact ih (x + 1) (by omega) (by omega) (fun z hz1 hz2 => hmid z (by omega) hz2)

private lemma prevFreeU_eq_of (fuel x y : ℕ) (h1 : y ≤ x) (h2 : x < y + fuel)
    (hy : y ∉ U412) (hmid : ∀ z, y < z → z ≤ x → z ∈ U412) :
    prevFreeU fuel x = y := by
  induction fuel generalizing x with
  | zero => omega
  | succ f ih =>
    simp only [prevFreeU]
    by_cases he : x = y
    · subst he
      have : memU x U412 ≠ true := mt (memU_iff x U412 u412_sorted).mp hy
      simp [Bool.eq_false_iff.mpr this]
    · have hm : memU x U412 = true := (memU_iff x U412 u412_sorted).mpr (hmid x (by omega) le_rfl)
      rw [if_pos hm]
      exact ih (x - 1) (by omega) (by omega) (fun z hz1 hz2 => hmid z hz1 (by omega))

private lemma rankU_eq_card (x : ℕ) :
    rankU x = ((Finset.range x).filter (fun z => z ∉ U412)).card := by
  unfold rankU
  rw [countLtU_eq x U412 u412_sorted]
  have hpart : (Finset.range x).card =
      ((Finset.range x).filter (fun z => z ∈ U412)).card +
      ((Finset.range x).filter (fun z => z ∉ U412)).card :=
    (Finset.card_filter_add_card_filter_not (fun z => z ∈ U412)).symm
  rw [Finset.card_range] at hpart
  have hlen : (U412.filter (fun u => decide (u < x))).length =
      ((Finset.range x).filter (fun z => z ∈ U412)).card := by
    have hnd : (U412.filter (fun u => decide (u < x))).Nodup :=
      (u412_sorted.imp ne_of_lt).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext z
    simp [Finset.mem_filter, Finset.mem_range]
    tauto
  omega

private lemma rankU_step (x y : ℕ) (hx : x ∉ U412) (hxy : x < y)
    (hmid : ∀ z, x < z → z < y → z ∈ U412) :
    rankU y = rankU x + 1 := by
  rw [rankU_eq_card x, rankU_eq_card y]
  have heq : (Finset.range y).filter (fun z => z ∉ U412) =
      insert x ((Finset.range x).filter (fun z => z ∉ U412)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hz, hzU⟩
      by_cases hlt : z < x
      · exact Or.inr ⟨hlt, hzU⟩
      · by_cases he : z = x
        · exact Or.inl he
        · exact absurd (hmid z (by omega) hz) hzU
    · rintro (rfl | ⟨hlt, hzU⟩)
      · exact ⟨hxy, hx⟩
      · exact ⟨by omega, hzU⟩
  rw [heq, Finset.card_insert_of_notMem (by simp)]

private lemma rankU_strictMono {x y : ℕ} (hx : x ∉ U412) (hxy : x < y) :
    rankU x < rankU y := by
  rw [rankU_eq_card x, rankU_eq_card y]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    exact ⟨by omega, hz.2⟩
  · intro heq
    have hxmem : x ∈ (Finset.range y).filter (fun z => z ∉ U412) := by
      simp [Finset.mem_filter, Finset.mem_range, hxy, hx]
    rw [← heq] at hxmem
    simp at hxmem

private def checkNoRun : ℕ → List ℕ → Bool
  | _, [] => true
  | r, [_] => Nat.blt r 10
  | r, a :: b :: rest =>
    Nat.blt r 10 &&
    if b == a + 1 then checkNoRun (r + 1) (b :: rest)
    else checkNoRun 1 (b :: rest)

private lemma u412_no_run10_b : checkNoRun 1 U412 = true := by decide +kernel

private lemma exists_free_in_10 (x : ℕ) : ∃ z, x ≤ z ∧ z < x + 10 ∧ z ∉ U412 := by
  have hstep : ∀ l' : List ℕ, l'.Pairwise (· < ·) →
      ∀ r' : ℕ, 1 ≤ r' → checkNoRun r' l' = true →
      ∀ (a' k : ℕ), a' ∈ l' → (∀ i < k, a' + i ∈ l') →
        (∀ h0, l'.head? = some h0 → a' = h0 → k + r' ≤ 10) ∧ k ≤ 9 := by
    intro l' hp' r' hr1 hc' a' k ha' hall'
    induction l' generalizing r' a' k with
    | nil => simp at ha'
    | cons x xs ih =>
      rw [List.pairwise_cons] at hp'
      rcases List.mem_cons.mp ha' with rfl | hmem
      · cases k with
        | zero =>
          cases xs with
          | nil =>
            simp only [checkNoRun] at hc'
            have hr' : r' < 10 := by simpa [Nat.blt_eq] using hc'
            exact ⟨fun _ _ _ => by omega, by omega⟩
          | cons y ys =>
            simp only [checkNoRun, Bool.and_eq_true] at hc'
            have hr' : r' < 10 := by simpa [Nat.blt_eq] using hc'.1
            exact ⟨fun _ _ _ => by omega, by omega⟩
        | succ k =>
          cases xs with
          | nil =>
            simp only [checkNoRun] at hc'
            have hr' : r' < 10 := by simpa [Nat.blt_eq] using hc'
            by_cases hk0 : k = 0
            · subst hk0; exact ⟨fun _ _ _ => by omega, by omega⟩
            · have h1 := hall' 1 (by omega)
              simp only [List.mem_singleton] at h1
              omega
          | cons y ys =>
            by_cases hk0 : k = 0
            · subst hk0
              simp only [checkNoRun, Bool.and_eq_true] at hc'
              have hr' : r' < 10 := by simpa [Nat.blt_eq] using hc'.1
              exact ⟨fun _ _ _ => by omega, by omega⟩
            · have h1 : a' + 1 ∈ y :: ys :=
                (List.mem_cons.mp (hall' 1 (by omega))).resolve_left (by omega)
              have hpw2 := List.pairwise_cons.mp hp'.2
              have hy_eq : y = a' + 1 := by
                have hlt := hp'.1 y (by simp)
                rcases List.mem_cons.mp h1 with rfl | hm
                · rfl
                · have := hpw2.1 (a' + 1) hm; omega
              simp only [checkNoRun, hy_eq, Bool.and_eq_true] at hc'
              rw [if_pos (by simp)] at hc'
              have hih := ih hp'.2 (r' + 1) (by omega) (by simpa [hy_eq] using hc'.2) (a' + 1) k (by simp [hy_eq]) (fun i hi => by
                have hm := hall' (i + 1) (by omega)
                rw [show a' + (i + 1) = a' + 1 + i by omega] at hm
                exact (List.mem_cons.mp hm).resolve_left (by omega))
              have hb := hih.1 (a' + 1) (by simp [hy_eq]) rfl
              exact ⟨fun _ _ _ => by omega, by omega⟩
      · cases xs with
        | nil => simp at hmem
        | cons y ys =>
          simp only [checkNoRun, Bool.and_eq_true] at hc'
          have hsub : ∀ i < k, a' + i ∈ y :: ys := fun i hi =>
            (List.mem_cons.mp (hall' i hi)).resolve_left (by have := hp'.1 a' hmem; omega)
          have hne_head : ∀ h0, (x :: y :: ys).head? = some h0 → a' ≠ h0 := fun h0 hh he => by
            simp only [List.head?_cons, Option.some.injEq] at hh
            have := hp'.1 a' hmem; omega
          split_ifs at hc'
          · have hih := ih hp'.2 (r' + 1) (by omega) hc'.2 a' k hmem hsub
            exact ⟨fun h0 hh he => absurd he (hne_head h0 hh), hih.2⟩
          · have hih := ih hp'.2 1 (by omega) hc'.2 a' k hmem hsub
            exact ⟨fun h0 hh he => absurd he (hne_head h0 hh), hih.2⟩
  by_contra hall; push Not at hall
  have h10 := (hstep U412 u412_sorted 1 (by omega) u412_no_run10_b x 10 (hall x le_rfl (by omega))
    (fun i hi => hall (x + i) (by omega) (by omega))).2
  omega

private lemma nextFreeU_free (x : ℕ) : nextFreeU 20 x ∉ U412 := by
  obtain ⟨z, hxz, hzx, hz⟩ := exists_free_in_10 x
  have hlt_aux : ∀ f a, a ≤ z → z < a + f → nextFreeU f a ∉ U412 := by
    intro f; induction f with
    | zero => intro a h1 h2; omega
    | succ f ih =>
      intro a h1 h2
      simp only [nextFreeU]
      by_cases hm : memU a U412 = true
      · rw [if_pos hm]
        have hne : a ≠ z := fun he => by subst he; exact hz ((memU_iff a U412 u412_sorted).mp hm)
        exact ih (a + 1) (by omega) (by omega)
      · rw [if_neg hm]; exact mt (memU_iff a U412 u412_sorted).mpr hm
  exact hlt_aux 20 x hxz (by omega)

private lemma pairs_covered (x y : ℕ) (hx_le : x ≤ 32631) (hxy : x < y) (hy_le : y ≤ 32634)
    (hx_free : x ∉ U412) (hy_free : y ∉ U412)
    (hmid : ∀ z, x < z → z < y → z ∈ U412) (heven : rankU x % 2 = 0) :
    (∃ c, (x, y, c) ∈ H412) ∨ (∀ c', y < c' → c' ≤ 48511 → ¬ IsTriplePal x y c') := by
  have hnext : nextFreeU 20 (x + 1) = y := by
    obtain ⟨w, hwx, hwx10, hw_free⟩ := exists_free_in_10 (x + 1)
    have hwy : y ≤ w := by
      by_contra hlt; push Not at hlt
      exact hw_free (hmid w (by omega) hlt)
    exact nextFreeU_eq_of 20 (x + 1) y (by omega) (by omega) hy_free
      (fun z hz1 hz2 => hmid z (by omega) hz2)
  have hx_m : memU x U412 = false :=
    Bool.eq_false_iff.mpr (mt (memU_iff x U412 u412_sorted).mp hx_free)
  by_cases h100 : x < 100
  · left
    have h := List.all_eq_true.mp ok_0_100 x (List.mem_range.mpr h100)
    simp only [hx_m, Bool.not_false, heven, hnext] at h
    cases hh : hasH x y H412 with
    | none => rw [hh] at h; simp at h
    | some c => exact ⟨c, hasH_imp_mem x y c H412 hh⟩
  · by_cases h1000 : x < 1000
    · obtain ⟨hd_pw, hd_m⟩ := dropLtH_spec 100 H412 h412_sorted
      rcases checkSmallWalk_sound 900 100 0 U412 (dropLtH 100 H412) u412_sorted hd_pw
        (fun _ _ => Iff.rfl) (fun _ _ => Nat.zero_add _) hd_m
        ok_100_1000 x (by omega) (by omega) hx_free heven y hxy hmid hy_free with ⟨c, hc⟩ | hm
      · exact Or.inl ⟨c, hc⟩
      · exact Or.inr (isMissBool_sound x y hm)
    · by_cases hyx : y = x + 1
      · subst hyx
        by_cases h5000 : x + 1 < 5000
        · by_cases hmod : ((x + 1) / 100) % 10 = (x + 1) % 10
          · have hmem_lo : x ∈ lo44List := by
              let q := (x + 1) / 1000
              let r := (x + 1) % 10
              let m := ((x + 1) / 10) % 10
              have hq1 : 1 ≤ q := by change 1 ≤ (x + 1) / 1000; omega
              have hq2 : q ≤ 4 := by change (x + 1) / 1000 ≤ 4; omega
              have hdiv10 : (x + 1) / 100 = (x + 1) / 10 / 10 := by rw [Nat.div_div_eq_div_mul]
              have hdiv100 : (x + 1) / 1000 = (x + 1) / 100 / 10 := by rw [Nat.div_div_eq_div_mul]
              have hdecomp : 1000 * q + 100 * r + 10 * m + r = x + 1 := by
                change 1000 * ((x + 1) / 1000) + 100 * ((x + 1) % 10) + 10 * (((x + 1) / 10) % 10) + ((x + 1) % 10) = x + 1
                omega
              unfold lo44List
              refine List.mem_flatMap.mpr ⟨q - 1, List.mem_range.mpr (by omega), ?_⟩
              refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
              refine List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), by
                rw [show q - 1 + 1 = q by omega, hdecomp]; omega⟩
            rcases checkLo44Walk_sound lo44List 0 U412 H412 lo44List_sorted u412_sorted h412_sorted
              (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Nat.zero_add _)
              (fun _ _ _ => Or.inr id) (fun _ _ _ ht _ => ht) ok_lo44_400
              x hmem_lo (by omega) hx_free hy_free heven with hmem | hbig
            · exact Or.inl ⟨_, hmem⟩
            · right; intro c' hc1 hc2 hp
              have ⟨_, hce⟩ := no_pal_44_lo_w4_succ x c' (by omega) (by omega) hc1 hc2 hp
              rw [hce] at hc2
              exact absurd hc2 (by omega)
          · right; intro c' hc1 hc2 hp
            exact hmod (no_pal_44_lo_w4_succ x c' (by omega) (by omega) hc1 hc2 hp).1
        · by_cases h10000 : x + 1 < 10000
          · right; exact fun c' hc1 hc2 => no_pal_44_hi_succ x c' (by omega) h10000 hc1 hc2
          · by_cases hx9999 : x = 9999
            · subst hx9999; left; exact ⟨19999, by decide +kernel⟩
            · right; exact fun c' hc1 hc2 => no_pal_55_succ x c' (by omega) (by omega) hc1 hc2
      · -- y > x + 1, so y - 1 ∈ U412 and 1000 ≤ y - 1 ≤ 32634
        have hu_mem : y - 1 ∈ U412 := hmid (y - 1) (by omega) (by omega)
        have h := checkNonconsWalk_sound U412 0 0 0 0 u412_sorted
          (fun z => by simp)
          (fun z _ hlt => by
            rw [countLtU_eq z U412 u412_sorted, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro v hv; have := hlt v hv; simp; omega)
          (fun h => absurd rfl h)
          ok_nonconsU (mt (memU_iff 0 U412 u412_sorted).mpr (by decide +kernel)) (y - 1) hu_mem (by omega) (by omega) x y (by omega) (by omega)
          hx_free hy_free hmid (by omega) heven
        right; exact isMissBool_sound x y h

private lemma witness_values (a : ℕ → ℕ) (ha : IsA371113 a) :
    a 48510 = 32631 ∧ a 48511 = 32634 := by
  have hprev_iff : ∀ x t0, (x ∈ (List.range t0).map a ↔ ∃ t < t0, a t = x) := fun x t0 => by
    simp [List.mem_map, List.mem_range]
  have hmem_hit : ∀ x y c, (x, y, c) ∈ H412 →
      (x < y ∧ y < c ∧ c ≤ 48511 ∧ x ∉ U412 ∧ y ∉ U412 ∧
        rankU x % 2 = 0 ∧ y = nextFreeU 20 (x + 1) ∧
        IsTriplePal x y c ∧ ∀ c', y < c' → c' < c → ¬ IsTriplePal x y c') := by
    intro x y c hm
    have h1 := List.all_eq_true.mp h412_all_hit (x, y, c) hm
    obtain ⟨hxy, hyc, _, hcl, hxU, hyU, hrank, hmid⟩ :=
      checkMetaWalk_sound H412 0 U412 h412_sorted u412_sorted
        (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Nat.zero_add _) h412_meta_walk (x, y, c) hm
    dsimp at hxy hyc hcl hxU hyU hrank hmid
    obtain ⟨hyc', hcl', hpal, hmin⟩ := isHitBool_sound x y c h1
    have hnext : y = nextFreeU 20 (x + 1) := by
      obtain ⟨w, hwx, hwx10, hw_free⟩ := exists_free_in_10 (x + 1)
      have hwy : y ≤ w := by
        by_contra hlt; push Not at hlt
        exact hw_free (hmid w hwx hlt)
      have hxy' : x + 1 ≤ y := by omega
      exact (nextFreeU_eq_of 20 (x + 1) y hxy' (by omega) hyU hmid).symm
    exact ⟨hxy, hyc, hcl, hxU, hyU, hrank, hnext, hpal, hmin⟩
  have huniq_H : ∀ x1 y1 x2 y2 c, (x1, y1, c) ∈ H412 → (x2, y2, c) ∈ H412 → x1 = x2 := by
    intro x1 y1 x2 y2 c h1 h2
    have hpw : H412.Pairwise (fun u v => u.2.2 ≠ v.2.2) :=
      List.pairwise_map.mp h412_vals_nodup
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp h2
    by_contra hne
    have hij : i ≠ j := fun he => by subst he; rw [hei] at hej; exact hne (congrArg Prod.fst hej)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := List.pairwise_iff_getElem.mp hpw i j hi hj h
      rw [hei, hej] at this; exact this rfl
    · have := List.pairwise_iff_getElem.mp hpw j i hj hi h
      rw [hei, hej] at this; exact this rfl
  have hend : countLtU 32631 U412 = 291 ∧ 32631 ∉ U412 ∧ 32632 ∈ U412 ∧ 32633 ∈ U412 ∧ 32634 ∉ U412 := by
    have h := endpoint_check
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
    exact ⟨h.1.1.1.1,
      mt (memU_iff 32631 U412 u412_sorted).mpr (by simp [h.1.1.1.2]),
      (memU_iff 32632 U412 u412_sorted).mp h.1.1.2,
      (memU_iff 32633 U412 u412_sorted).mp h.1.2,
      mt (memU_iff 32634 U412 u412_sorted).mpr h.2⟩
  have hrank_32631 : rankU 32631 = 32340 := by unfold rankU; omega
  have hrank_32634 : rankU 32634 = 32341 := by
    rw [rankU_step 32631 32634 hend.2.1 (by omega) (fun z hz1 hz2 => by
      have : z = 32632 ∨ z = 32633 := by omega
      rcases this with rfl | rfl <;> [exact hend.2.2.1; exact hend.2.2.2.1])]
    omega
  have hinv : ∀ k : ℕ, k ≤ 16170 →
      a (3 * k) ∉ U412 ∧ rankU (a (3 * k)) = 2 * k ∧ a (3 * k) ≤ 32631 ∧
      (∀ t < 3 * k, t % 3 ≠ 2 → a t < a (3 * k)) ∧
      (∀ j < k, ∀ c, (a (3 * j), a (3 * j + 1), c) ∈ H412 → a (3 * j + 2) = c) ∧
      (∀ j < k, (∀ c, (a (3 * j), a (3 * j + 1), c) ∉ H412) → 48511 < a (3 * j + 2)) ∧
      (∀ u ∈ U412, u < a (3 * k) → ∃ j < k, a (3 * j + 2) = u) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      cases k with
      | zero =>
        have ha0 : a 0 = 0 := ha.1
        have h0U : 0 ∉ U412 := mt (memU_iff 0 U412 u412_sorted).mpr (by decide +kernel)
        have hr0 : rankU 0 = 0 := by rw [rankU_eq_card]; simp
        rw [ha0]
        exact ⟨h0U, hr0, by omega, fun t ht => by omega, fun j hj => by omega,
          fun j hj => by omega, fun u _ hu => by omega⟩
      | succ k =>
        obtain ⟨hak_U, hrank_ak, hak_le, hlt_non, hhit_ih, hmiss_ih, hem_ih⟩ := ih k (by omega) (by omega)
        set x := a (3 * k)
        set y := nextFreeU 20 (x + 1)
        have hy_spec : x + 1 ≤ y ∧ y ∉ U412 ∧ ∀ z, x < z → z < y → z ∈ U412 := by
          have := nextFreeU_spec 20 (x + 1) y rfl (nextFreeU_free (x + 1))
          exact ⟨this.1, this.2.1, fun z hz1 hz2 => this.2.2 z (by omega) hz2⟩
        have hrank_y : rankU y = 2 * k + 1 := by
          rw [rankU_step x y hak_U (by omega) hy_spec.2.2, hrank_ak]
        have hy_le : y ≤ 32634 := by
          by_contra hgt; push Not at hgt
          have := rankU_strictMono hend.2.2.2.2 hgt
          omega
        have hem_lt_y : ∀ u ∈ U412, u < y → ∃ j < k, a (3 * j + 2) = u := by
          intro u hu huy
          have hmem_map : u ∈ H412.map (fun t => t.2.2) := h412_vals_perm.symm.mem_iff.mp hu
          obtain ⟨⟨ux, uy, uc⟩, hmem_t, huc⟩ := List.mem_map.mp hmem_map
          dsimp at huc; rw [huc] at hmem_t
          obtain ⟨huxy, huyu, _, hux_U, huy_U, hux_ev, hnext_u, _, _⟩ := hmem_hit ux uy u hmem_t
          have hux_lt_x : ux < x := by
            by_contra hge; push Not at hge
            by_cases he : ux = x
            · subst he
              have : uy = y := hnext_u
              omega
            · by_cases h1 : ux < y
              · exact hux_U (hy_spec.2.2 ux (by omega) h1)
              · omega
          have hr_lt : rankU ux < 2 * k := by
            rw [← hrank_ak]; exact rankU_strictMono hux_U hux_lt_x
          set j := rankU ux / 2
          have hjk : j < k := by omega
          have hj_inv := ih j (by omega) (by omega)
          have haj_eq : a (3 * j) = ux := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := rankU_strictMono hj_inv.1 hlt; omega
            · have := rankU_strictMono hux_U hgt; omega
          have haj1_eq : a (3 * j + 1) = uy := by
            -- Apply ih at j+1 ≤ k to get a(3*j+1) = nextFreeU 20 (ux+1) = uy
            have hjp1 := ih (j + 1) (by omega) (by omega)
            have haj1_U : a (3 * j + 1) ∉ U412 := by
              by_contra hm
              have ⟨j', hj', hej'⟩ := hjp1.2.2.2.2.2.2 (a (3 * j + 1)) hm
                (hjp1.2.2.2.1 (3 * j + 1) (by omega) (by omega))
              exact (ha.2 (max (3 * j + 1) (3 * j' + 2))).1 (by
                by_cases hcmp : 3 * j' + 2 < 3 * j + 1
                · rw [max_eq_left (by omega)]
                  exact (hprev_iff _ _).mpr ⟨3 * j' + 2, hcmp, hej'⟩
                · have hne' : 3 * j + 1 < 3 * j' + 2 := by omega
                  rw [max_eq_right (by omega)]
                  exact (hprev_iff _ _).mpr ⟨3 * j + 1, hne', hej'.symm⟩)
            have haj1_gt : ux < a (3 * j + 1) := by
              rw [← haj_eq]
              by_contra hle; push Not at hle
              rcases Nat.lt_or_eq_of_le hle with hlt | heq
              · rcases (ha.2 (3 * j)).2.2 (a (3 * j + 1)) hlt with hm | ⟨hm, _⟩
                · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
                  exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
                · omega
              · exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨3 * j, by omega, heq.symm⟩)
            have haj1_lt : a (3 * j + 1) < a (3 * (j + 1)) :=
              hjp1.2.2.2.1 (3 * j + 1) (by omega) (by omega)
            have hr_gt : 2 * j < rankU (a (3 * j + 1)) := by
              rw [← hj_inv.2.1]; exact rankU_strictMono hj_inv.1 (by rwa [haj_eq])
            have hr_lt' : rankU (a (3 * j + 1)) < 2 * (j + 1) := by
              rw [← hjp1.2.1]; exact rankU_strictMono haj1_U haj1_lt
            have hr_y : rankU uy = 2 * j + 1 := by
              have hny := nextFreeU_spec 20 (ux + 1) uy hnext_u.symm huy_U
              rw [rankU_step ux uy hux_U huxy (fun z hz1 hz2 => hny.2.2 z (by omega) hz2)]
              omega
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := rankU_strictMono haj1_U hlt; omega
            · have := rankU_strictMono huy_U hgt; omega
          exact ⟨j, hjk, hhit_ih j hjk u (by rwa [haj_eq, haj1_eq])⟩
        have hy_eq : a (3 * k + 1) = y := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            have hy_used : y ∈ (List.range (3 * k + 1)).map a := by
              rcases (ha.2 (3 * k + 1)).2.2 y hgt with hm | ⟨hm, _⟩
              · exact hm
              · omega
            obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hy_used
            by_cases htm : t % 3 = 2
            · set j := t / 3
              have hjk : j < k := by omega
              have htj : t = 3 * j + 2 := by omega
              rw [htj] at hta
              by_cases hex : ∃ c, (a (3 * j), a (3 * j + 1), c) ∈ H412
              · obtain ⟨c, hc⟩ := hex
                have hac := hhit_ih j hjk c hc
                have hcU : c ∈ U412 := h412_vals_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hc, rfl⟩)
                rw [hac] at hta; rw [hta] at hcU; exact hy_spec.2.1 hcU
              · push Not at hex
                have hbig := hmiss_ih j hjk hex
                omega
            · by_cases ht3 : t < 3 * k
              · have := hlt_non t ht3 htm; omega
              · have : t = 3 * k := by omega
                rw [this] at hta; omega
          · by_contra hlt; push Not at hlt
            by_cases h1 : a (3 * k + 1) < x
            · rcases (ha.2 (3 * k)).2.2 (a (3 * k + 1)) h1 with hm | ⟨hm, _⟩
              · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
                exact (ha.2 (3 * k + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
              · omega
            · by_cases h2 : a (3 * k + 1) = x
              · exact (ha.2 (3 * k + 1)).1 ((hprev_iff _ _).mpr ⟨3 * k, by omega, h2.symm⟩)
              · have hU := hy_spec.2.2 (a (3 * k + 1)) (by omega) hlt
                obtain ⟨j, hjk, haj⟩ := hem_lt_y (a (3 * k + 1)) hU hlt
                exact (ha.2 (3 * k + 1)).1 ((hprev_iff _ _).mpr ⟨3 * j + 2, by omega, haj⟩)
        have hnot_used_hit : ∀ c, (x, y, c) ∈ H412 → c ∉ (List.range (3 * k + 2)).map a := by
          intro c hc hm
          obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
          obtain ⟨_, hyc, hcl, _, _, _, _, _, _⟩ := hmem_hit x y c hc
          by_cases htm : t % 3 = 2
          · set j := t / 3
            have hjk : j < k := by omega
            have htj : t = 3 * j + 2 := by omega
            rw [htj] at hta
            by_cases hex : ∃ c', (a (3 * j), a (3 * j + 1), c') ∈ H412
            · obtain ⟨c', hc'⟩ := hex
              have hce : c' = c := by rw [← hhit_ih j hjk c' hc', hta]
              have hxe := huniq_H (a (3 * j)) (a (3 * j + 1)) x y c (hce ▸ hc') hc
              have hlt_j : a (3 * j) < x := hlt_non (3 * j) (by omega) (by omega)
              omega
            · push Not at hex
              have hbig := hmiss_ih j hjk hex
              omega
          · by_cases ht3 : t < 3 * k
            · have := hlt_non t ht3 htm; omega
            · have : t = 3 * k ∨ t = 3 * k + 1 := by omega
              rcases this with rfl | rfl <;> omega
        have hstep_third : (∀ c, (x, y, c) ∈ H412 → a (3 * k + 2) = c) ∧
            ((∀ c, (x, y, c) ∉ H412) → 48511 < a (3 * k + 2)) := by
          rcases pairs_covered x y hak_le (by omega) hy_le hak_U hy_spec.2.1
              hy_spec.2.2 (by omega) with ⟨c, hc⟩ | hmiss
          · obtain ⟨_, hyc, hcl, _, _, _, _, hpal, hmin⟩ := hmem_hit x y c hc
            have ha2_eq : a (3 * k + 2) = c := by
              apply le_antisymm
              · by_contra hgt; push Not at hgt
                rcases (ha.2 (3 * k + 2)).2.2 c hgt with hm | ⟨_, hnp⟩
                · exact hnot_used_hit c hc hm
                · exact hnp (by simpa [show 3 * k + 2 - 2 = 3 * k by omega,
                    show 3 * k + 2 - 1 = 3 * k + 1 by omega, hy_eq] using hpal)
              · by_contra hlt; push Not at hlt
                have hp2 : IsTriplePal x y (a (3 * k + 2)) := by
                  have := (ha.2 (3 * k + 2)).2.1 (by omega)
                  simpa [show 3 * k + 2 - 2 = 3 * k by omega,
                    show 3 * k + 2 - 1 = 3 * k + 1 by omega, hy_eq] using this
                by_cases h1 : a (3 * k + 2) < y
                · rcases (ha.2 (3 * k + 1)).2.2 (a (3 * k + 2)) (by omega) with hm | ⟨hm, _⟩
                  · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
                    exact (ha.2 (3 * k + 2)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
                  · omega
                · by_cases h2 : a (3 * k + 2) = y
                  · exact (ha.2 (3 * k + 2)).1 ((hprev_iff _ _).mpr ⟨3 * k + 1, by omega, by omega⟩)
                  · exact hmin (a (3 * k + 2)) (by omega) hlt hp2
            refine ⟨fun c' hc' => ?_, fun hno => absurd hc (hno c)⟩
            have heq : c' = c := by
              obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hc'
              obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp hc
              by_contra hne
              have hij : i ≠ j := fun he => by subst he; rw [hei] at hej; exact hne (congrArg (·.2.2) hej)
              rcases Nat.lt_or_gt_of_ne hij with h | h
              · have := List.pairwise_iff_getElem.mp h412_sorted i j hi hj h
                rw [hei, hej] at this; dsimp at this; omega
              · have := List.pairwise_iff_getElem.mp h412_sorted j i hj hi h
                rw [hei, hej] at this; dsimp at this; omega
            rw [ha2_eq, heq]
          · refine ⟨fun c hc => ?_, fun _ => ?_⟩
            · obtain ⟨_, hyc, hcl, _, _, _, _, hpal, _⟩ := hmem_hit x y c hc
              exact absurd hpal (hmiss c hyc hcl)
            · by_contra hle; push Not at hle
              have hp2 : IsTriplePal x y (a (3 * k + 2)) := by
                have := (ha.2 (3 * k + 2)).2.1 (by omega)
                simpa [show 3 * k + 2 - 2 = 3 * k by omega,
                  show 3 * k + 2 - 1 = 3 * k + 1 by omega, hy_eq] using this
              by_cases h1 : a (3 * k + 2) < y
              · rcases (ha.2 (3 * k + 1)).2.2 (a (3 * k + 2)) (by omega) with hm | ⟨hm, _⟩
                · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
                  exact (ha.2 (3 * k + 2)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
                · omega
              · by_cases h2 : a (3 * k + 2) = y
                · exact (ha.2 (3 * k + 2)).1 ((hprev_iff _ _).mpr ⟨3 * k + 1, by omega, by omega⟩)
                · exact hmiss (a (3 * k + 2)) (by omega) hle hp2
        set z := nextFreeU 20 (y + 1)
        have hz_spec : y + 1 ≤ z ∧ z ∉ U412 ∧ ∀ w, y < w → w < z → w ∈ U412 := by
          have := nextFreeU_spec 20 (y + 1) z rfl (nextFreeU_free (y + 1))
          exact ⟨this.1, this.2.1, fun w hw1 hw2 => this.2.2 w (by omega) hw2⟩
        have hrank_z : rankU z = 2 * (k + 1) := by
          rw [rankU_step y z hy_spec.2.1 (by omega) hz_spec.2.2, hrank_y]; omega
        have hz_le : z ≤ 32631 := by
          by_contra hgt; push Not at hgt
          have := rankU_strictMono hend.2.1 hgt
          omega
        have hem_lt_z : ∀ u ∈ U412, u < z → ∃ j < k + 1, a (3 * j + 2) = u := by
          intro u hu huz
          by_cases h1 : u < y
          · obtain ⟨j, hjk, hj⟩ := hem_lt_y u hu h1
            exact ⟨j, by omega, hj⟩
          · have hmem_map : u ∈ H412.map (fun t => t.2.2) := h412_vals_perm.symm.mem_iff.mp hu
            obtain ⟨⟨ux, uy, uc⟩, hmem_t, huc⟩ := List.mem_map.mp hmem_map
            dsimp at huc; rw [huc] at hmem_t
            obtain ⟨huxy, huyu, _, hux_U, huy_U, hux_ev, hnext_u, _, _⟩ := hmem_hit ux uy u hmem_t
            have hux_le_x : ux ≤ x := by
              by_contra hgt; push Not at hgt
              by_cases hlt1 : ux < y
              · exact hux_U (hy_spec.2.2 ux hgt hlt1)
              · by_cases he : ux = y
                · rw [he] at huxy; exact huy_U (hz_spec.2.2 uy huxy (by omega))
                · by_cases hlt : ux < z
                  · exact hux_U (hz_spec.2.2 ux (by omega) hlt)
                  · omega
            by_cases he : ux = x
            · subst he
              have : uy = y := hnext_u
              subst this
              exact ⟨k, by omega, hstep_third.1 u hmem_t⟩
            · have hr_lt : rankU ux < 2 * k := by
                rw [← hrank_ak]; exact rankU_strictMono hux_U (Nat.lt_of_le_of_ne hux_le_x he)
              set j := rankU ux / 2
              have hjk : j < k := by omega
              have hj_inv := ih j (by omega) (by omega)
              have haj_eq : a (3 * j) = ux := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · have := rankU_strictMono hj_inv.1 hlt; omega
                · have := rankU_strictMono hux_U hgt; omega
              have hjp1 := ih (j + 1) (by omega) (by omega)
              have haj1_U : a (3 * j + 1) ∉ U412 := by
                by_contra hm
                have ⟨j', hj', hej'⟩ := hjp1.2.2.2.2.2.2 (a (3 * j + 1)) hm
                  (hjp1.2.2.2.1 (3 * j + 1) (by omega) (by omega))
                exact (ha.2 (max (3 * j + 1) (3 * j' + 2))).1 (by
                  by_cases hcmp : 3 * j' + 2 < 3 * j + 1
                  · rw [max_eq_left (by omega)]
                    exact (hprev_iff _ _).mpr ⟨3 * j' + 2, hcmp, hej'⟩
                  · have hne' : 3 * j + 1 < 3 * j' + 2 := by omega
                    rw [max_eq_right (by omega)]
                    exact (hprev_iff _ _).mpr ⟨3 * j + 1, hne', hej'.symm⟩)
              have haj1_gt : ux < a (3 * j + 1) := by
                rw [← haj_eq]
                by_contra hle; push Not at hle
                rcases Nat.lt_or_eq_of_le hle with hlt | heq
                · rcases (ha.2 (3 * j)).2.2 (a (3 * j + 1)) hlt with hm | ⟨hm, _⟩
                  · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
                    exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
                  · omega
                · exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨3 * j, by omega, heq.symm⟩)
              have haj1_lt : a (3 * j + 1) < a (3 * (j + 1)) :=
                hjp1.2.2.2.1 (3 * j + 1) (by omega) (by omega)
              have hr_gt : 2 * j < rankU (a (3 * j + 1)) := by
                rw [← hj_inv.2.1]; exact rankU_strictMono hj_inv.1 (by rwa [haj_eq])
              have hr_lt' : rankU (a (3 * j + 1)) < 2 * (j + 1) := by
                rw [← hjp1.2.1]; exact rankU_strictMono haj1_U haj1_lt
              have hr_y : rankU uy = 2 * j + 1 := by
                have hny := nextFreeU_spec 20 (ux + 1) uy hnext_u.symm huy_U
                rw [rankU_step ux uy hux_U huxy (fun w hw1 hw2 => hny.2.2 w (by omega) hw2)]
                omega
              have haj1_eq : a (3 * j + 1) = uy := by
                by_contra hne
                rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                · have := rankU_strictMono haj1_U hlt; omega
                · have := rankU_strictMono huy_U hgt; omega
              exact ⟨j, by omega, hhit_ih j hjk u (by rwa [haj_eq, haj1_eq])⟩
        have ha_next : a (3 * (k + 1)) = z := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            rcases (ha.2 (3 * (k + 1))).2.2 z hgt with hm | ⟨hm, _⟩
            · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
              by_cases htm : t % 3 = 2
              · set j := t / 3
                have hjk : j < k + 1 := by omega
                have htj : t = 3 * j + 2 := by omega
                rw [htj] at hta
                by_cases hjk' : j < k
                · by_cases hex : ∃ c, (a (3 * j), a (3 * j + 1), c) ∈ H412
                  · obtain ⟨c, hc⟩ := hex
                    have hcU : c ∈ U412 := h412_vals_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hc, rfl⟩)
                    rw [hhit_ih j hjk' c hc] at hta; rw [hta] at hcU; exact hz_spec.2.1 hcU
                  · push Not at hex; have := hmiss_ih j hjk' hex; omega
                · have hjeq : j = k := by omega
                  rw [hjeq] at hta
                  by_cases hex : ∃ c, (x, y, c) ∈ H412
                  · obtain ⟨c, hc⟩ := hex
                    have hcU : c ∈ U412 := h412_vals_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hc, rfl⟩)
                    rw [hstep_third.1 c hc] at hta; rw [hta] at hcU; exact hz_spec.2.1 hcU
                  · push Not at hex; have := hstep_third.2 hex; omega
              · by_cases ht3 : t < 3 * k
                · have := hlt_non t ht3 htm; omega
                · have : t = 3 * k ∨ t = 3 * k + 1 := by omega
                  rcases this with rfl | rfl <;> omega
            · omega
          · by_contra hlt; push Not at hlt
            by_cases h1 : a (3 * (k + 1)) < y
            · rcases (ha.2 (3 * k + 1)).2.2 (a (3 * (k + 1))) (by omega) with hm | ⟨hm, _⟩
              · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
                exact (ha.2 (3 * (k + 1))).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
              · omega
            · by_cases h2 : a (3 * (k + 1)) = y
              · exact (ha.2 (3 * (k + 1))).1 ((hprev_iff _ _).mpr ⟨3 * k + 1, by omega, by omega⟩)
              · have hU := hz_spec.2.2 (a (3 * (k + 1))) (by omega) hlt
                obtain ⟨j, hjk, haj⟩ := hem_lt_z (a (3 * (k + 1))) hU hlt
                exact (ha.2 (3 * (k + 1))).1 ((hprev_iff _ _).mpr ⟨3 * j + 2, by omega, haj⟩)
        rw [ha_next]
        refine ⟨hz_spec.2.1, hrank_z, hz_le, ?_, ?_, ?_, hem_lt_z⟩
        · intro t ht htm
          by_cases ht3 : t < 3 * k
          · have := hlt_non t ht3 htm; omega
          · have : t = 3 * k ∨ t = 3 * k + 1 := by omega
            rcases this with rfl | rfl <;> omega
        · intro j hj c hc
          by_cases hjk : j < k
          · exact hhit_ih j hjk c hc
          · have hjeq : j = k := by omega
            rw [hjeq] at hc ⊢
            rw [hy_eq] at hc
            exact hstep_third.1 c hc
        · intro j hj hno
          by_cases hjk : j < k
          · exact hmiss_ih j hjk hno
          · have hjeq : j = k := by omega
            rw [hjeq] at hno ⊢
            rw [hy_eq] at hno
            exact hstep_third.2 hno
  obtain ⟨ha_U, hrank_a, ha_le, hlt_non, hhit_all, hmiss_all, _⟩ := hinv 16170 le_rfl
  have ha48510 : a 48510 = 32631 := by
    change a (3 * 16170) = 32631
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := rankU_strictMono ha_U hlt; omega
    · omega
  have ha48511 : a 48511 = 32634 := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt
      rcases (ha.2 48511).2.2 32634 hgt with hm | ⟨hm, _⟩
      · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
        by_cases htm : t % 3 = 2
        · set j := t / 3
          have hjk : j < 16170 := by omega
          have htj : t = 3 * j + 2 := by omega
          rw [htj] at hta
          by_cases hex : ∃ c, (a (3 * j), a (3 * j + 1), c) ∈ H412
          · obtain ⟨c, hc⟩ := hex
            have hcU : c ∈ U412 := h412_vals_perm.mem_iff.mp (List.mem_map.mpr ⟨_, hc, rfl⟩)
            rw [hhit_all j hjk c hc] at hta; rw [hta] at hcU; exact hend.2.2.2.2 hcU
          · push Not at hex; have := hmiss_all j hjk hex; omega
        · by_cases ht3 : t < 3 * 16170
          · have := hlt_non t ht3 htm; omega
          · have ht48 : t = 48510 := by omega
            have hcontra : (32631 : ℕ) = 32634 := by rw [← ha48510, ← ht48, hta]
            exact absurd hcontra (by decide)
      · omega
    · by_contra hlt; push Not at hlt
      by_cases h1 : a 48511 < 32631
      · rcases (ha.2 48510).2.2 (a 48511) (by omega) with hm | ⟨hm, _⟩
        · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
          exact (ha.2 48511).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
        · omega
      · by_cases h2 : a 48511 = 32631
        · exact (ha.2 48511).1 ((hprev_iff _ _).mpr ⟨48510, by omega, by omega⟩)
        · have hcase : a 48511 = 32632 ∨ a 48511 = 32633 := by omega
          have hU : a 48511 ∈ U412 := by
            rcases hcase with h | h <;> rw [h] <;> [exact hend.2.2.1; exact hend.2.2.2.1]
          have hmem_map := h412_vals_perm.symm.mem_iff.mp hU
          obtain ⟨⟨ux, uy, uc⟩, hmem_t, huc⟩ := List.mem_map.mp hmem_map
          dsimp at huc; rw [huc] at hmem_t
          obtain ⟨huxy, huyu, _, hux_U, huy_U, hux_ev, hnext_u, _, _⟩ := hmem_hit ux uy (a 48511) hmem_t
          have hux_lt : ux < 32631 := by
            by_contra hge; push Not at hge
            have he : ux = 32631 := by omega
            subst he
            have : uy = 32634 := by
              rw [hnext_u]
              exact nextFreeU_eq_of 20 32632 32634 (by omega) (by omega) hend.2.2.2.2
                (fun z hz1 hz2 => by
                  have : z = 32632 ∨ z = 32633 := by omega
                  rcases this with rfl | rfl <;> [exact hend.2.2.1; exact hend.2.2.2.1])
            omega
          have hr_lt : rankU ux < 32340 := by
            rw [← hrank_32631]; exact rankU_strictMono hux_U hux_lt
          set j := rankU ux / 2
          have hjk : j < 16170 := by omega
          have hj_inv := hinv j (by omega)
          have hjp1 := hinv (j + 1) (by omega)
          have haj_eq : a (3 * j) = ux := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
            · have := rankU_strictMono hj_inv.1 hlt'; omega
            · have := rankU_strictMono hux_U hgt'; omega
          have haj1_U : a (3 * j + 1) ∉ U412 := by
            by_contra hm
            have ⟨j', hj', hej'⟩ := hjp1.2.2.2.2.2.2 (a (3 * j + 1)) hm
              (hjp1.2.2.2.1 (3 * j + 1) (by omega) (by omega))
            exact (ha.2 (max (3 * j + 1) (3 * j' + 2))).1 (by
              by_cases hcmp : 3 * j' + 2 < 3 * j + 1
              · rw [max_eq_left (by omega)]
                exact (hprev_iff _ _).mpr ⟨3 * j' + 2, hcmp, hej'⟩
              · have hne' : 3 * j + 1 < 3 * j' + 2 := by omega
                rw [max_eq_right (by omega)]
                exact (hprev_iff _ _).mpr ⟨3 * j + 1, hne', hej'.symm⟩)
          have haj1_gt : ux < a (3 * j + 1) := by
            rw [← haj_eq]
            by_contra hle; push Not at hle
            rcases Nat.lt_or_eq_of_le hle with hlt' | heq
            · rcases (ha.2 (3 * j)).2.2 (a (3 * j + 1)) hlt' with hm | ⟨hm, _⟩
              · obtain ⟨t, ht, hta⟩ := (hprev_iff _ _).mp hm
                exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨t, by omega, hta⟩)
              · omega
            · exact (ha.2 (3 * j + 1)).1 ((hprev_iff _ _).mpr ⟨3 * j, by omega, heq.symm⟩)
          have haj1_lt : a (3 * j + 1) < a (3 * (j + 1)) :=
            hjp1.2.2.2.1 (3 * j + 1) (by omega) (by omega)
          have hr_gt : 2 * j < rankU (a (3 * j + 1)) := by
            rw [← hj_inv.2.1]; exact rankU_strictMono hj_inv.1 (by rwa [haj_eq])
          have hr_lt' : rankU (a (3 * j + 1)) < 2 * (j + 1) := by
            rw [← hjp1.2.1]; exact rankU_strictMono haj1_U haj1_lt
          have hr_y : rankU uy = 2 * j + 1 := by
            have hny := nextFreeU_spec 20 (ux + 1) uy hnext_u.symm huy_U
            rw [rankU_step ux uy hux_U huxy (fun w hw1 hw2 => hny.2.2 w (by omega) hw2)]
            omega
          have haj1_eq : a (3 * j + 1) = uy := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
            · have := rankU_strictMono haj1_U hlt'; omega
            · have := rankU_strictMono huy_U hgt'; omega
          have hemit := hhit_all j hjk (a 48511) (by rwa [haj_eq, haj1_eq])
          exact (ha.2 48511).1 ((hprev_iff _ _).mpr ⟨3 * j + 2, by omega, hemit⟩)
  exact ⟨ha48510, ha48511⟩

end OMA.P_oeis_a371113_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a371113_c2.main :=
  ⟨OMA.P_oeis_a371113_c2.exists_a371113,
   OMA.P_oeis_a371113_c2.unique_a371113,
   OMA.P_oeis_a371113_c2.bijective_a371113,
   OMA.P_oeis_a371113_c2.firstPair_eq,
   fun a ha => by
     obtain ⟨h1, h2⟩ := OMA.P_oeis_a371113_c2.witness_values a ha
     exact ⟨h1, h2, by omega⟩,
   fun a ha hconj => by
     obtain ⟨h1, h2⟩ := OMA.P_oeis_a371113_c2.witness_values a ha
     have hc := hconj 16170
     change a 48511 - a 48510 = 1 ∨ a 48511 - a 48510 = 2 at hc
     omega⟩
