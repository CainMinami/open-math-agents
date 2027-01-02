import OMAReductions.R_oeis_a357449_R1_H2_R1

-- SPDX-License-Identifier: Apache-2.0
-- Reduction oeis-a357449.R1.H2.R1.H2.R1 of step oeis-a357449.R1.H2.R1.H2
-- Credit: @snowmanonice
-- Source: OEIS A357449 (Scott R. Shannon), statement by @jarrettbranch.
-- Uses @perturbedmuffin's greedy setup and @Zihanbubu's boundary step.
-- @ytako6706-max noted the single complement at the current record on the board.
-- Related prior notes on the root board: @wzwzwz9394 #2389258 (prefix counting),
-- @vavo #3131956 and #3132073 (translated offsets and first crossings).
-- Here we bound the number of possible record values at fixed width.
-- Source: https://lefttosolve.com/p/oeis-a357449.R1.H2.R1.H2
namespace OMA.R_oeis_a357449_R1_H2_R1_H2_R1
open OMA.S_oeis_a357449 OMA.R_oeis_a357449_R1 Finset

theorem value_bin (x : ℕ) : Nat.ofDigits 2 (bin x).reverse = x := by
  by_cases h : x = 0
  · subst x
    rfl
  simp only [bin, if_neg h, List.reverse_reverse, Nat.ofDigits_digits]

theorem append_value {x : ℕ} {p q : List ℕ} (e : bin x = p ++ q) :
    x = Nat.ofDigits 2 q.reverse + 2 ^ q.length * Nat.ofDigits 2 p.reverse := by
  have v := value_bin x
  rw [e, List.reverse_append, Nat.ofDigits_append, List.length_reverse] at v
  exact v.symm

theorem prefix_bound {x y : ℕ} {t : List ℕ} (e : bin y = bin x ++ t) (h : y < 2*x) :
    y = x := by
  have eq := append_value e
  rw [value_bin] at eq
  rcases t with _ | ⟨d,t⟩
  · rw [List.append_nil] at e
    exact (value_bin y).symm.trans ((congrArg (fun l : List ℕ => Nat.ofDigits 2 l.reverse) e).trans (value_bin x))
  · have b : 2 ≤ 2 ^ (d :: t).length :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ (d :: t).length by simp)
    have := Nat.mul_le_mul_right x b
    omega

theorem same_start {x y : ℕ} {u v : List ℕ} (h : bin x ++ u = bin y ++ v)
    (hxy : x < 2*y) (hyx : y < 2*x) : x = y := by
  rcases List.append_eq_append_iff.mp h with ⟨t,e,_⟩ | ⟨t,e,_⟩
  · exact (prefix_bound e hyx).symm
  · exact prefix_bound e hxy

theorem forced {n v : ℕ} (hn : 0 < n) (hv : 0 < v) (hs : v < a n)
    (hu : v ∉ pre n) :
    (bin (v + (pre n).foldr max 0)).IsInfix ((pre n).flatMap bin) := by
  by_contra missing
  have ne : pre n ≠ [] := by
    cases n with
    | zero => omega
    | succ i => exact pre_ne_nil i
  apply hs.not_ge
  unfold a OMA.S_oeis_a357449.next
  rw [if_neg ne]
  exact Nat.sInf_le (show v ∈ {x | 0 < x ∧ x ∉ pre n ∧
    ¬ (bin (x + (pre n).foldr max 0)).IsInfix ((pre n).flatMap bin)} from ⟨hv,hu,missing⟩)

theorem bin_pos (x : ℕ) : 0 < (bin x).length := by
  by_cases e : x = 0
  · subst x
    decide
  exact len_bin_gt x 0 (by simp; omega)

theorem lengths (n : ℕ) : (pre n).length = n ∧ n ≤ ((pre n).flatMap bin).length := by
  induction n with
  | zero => simp [pre]
  | succ i ih =>
    have z := bin_pos (a i)
    unfold a at z
    simp only [pre, List.length_append, List.length_cons, List.length_nil, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

theorem start_index {l y : List ℕ} (h : y.IsInfix l) :
    ∃ i ≤ l.length, ∃ v, l.drop i = y ++ v := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨u.length, by simp, v, by simp⟩

/-- Every unused upper-half candidate consumes its own start in the old text. -/
theorem large_unused (n : ℕ) (hn : 0 < n) :
    (Ico (a n / 2 + 1) (a n) \ (pre n).toFinset).card ≤ ((pre n).flatMap bin).length + 1 := by
  let S := Ico (a n / 2 + 1) (a n) \ (pre n).toFinset
  let w := (pre n).flatMap bin
  let M := (pre n).foldr max 0
  have loc (x : ℕ) (hx : x ∈ S) :
      ∃ i ≤ w.length, ∃ v, w.drop i = bin (x+M) ++ v := by
    simp only [S,mem_sdiff,mem_Ico,List.mem_toFinset] at hx
    exact start_index (forced hn (by omega) hx.1.2 hx.2)
  choose f hf vf hv using loc
  let F (x : ℕ) := if hx : x ∈ S then f x hx else 0
  have eq (x : ℕ) (hx : x ∈ S) : w.drop (F x) = bin (x+M) ++ vf x hx := by
    rw [show F x = f x hx by simp [F,hx]]
    exact hv x hx
  suffices S.card ≤ (range (w.length+1)).card by simpa only [card_range] using this
  apply card_le_card_of_injOn F
  · intro x hx
    exact mem_range.mpr (by simpa [F,show x ∈ S from hx] using hf x hx)
  · intro x hx y hy hxy
    have e := (eq x hx).symm.trans ((congrArg (fun z => w.drop z) hxy).trans (eq y hy))
    have ax := mem_Ico.mp (mem_sdiff.mp (show x ∈ S from hx)).1
    have ay := mem_Ico.mp (mem_sdiff.mp (show y ∈ S from hy)).1
    exact Nat.add_right_cancel (same_start e (by omega) (by omega))

theorem growth (n : ℕ) (hn : 0 < n) :
    a n ≤ 2*n + 2*((pre n).flatMap bin).length + 4 := by
  have c := large_unused n hn
  have d := card_le_card_sdiff_add_card (s := Ico (a n / 2 + 1) (a n)) (t := (pre n).toFinset)
  rw [Nat.card_Ico] at d
  have u := (pre n).toFinset_card_le
  rw [(lengths n).1] at u
  omega

theorem exp_room (k : ℕ) (hk : 16 ≤ k) : 64 * (k+1) + 6 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

theorem room {m n : ℕ} (hn : 128 ≤ n) (hm : m ≤ n) (hp : 0 < m) :
    8*(bin (m + a n)).length ≤ ((pre n).flatMap bin).length := by
  let w := ((pre n).flatMap bin).length
  have hw : n ≤ w := (lengths n).2
  have hx : a n ≤ 2*n + 2*w + 4 := growth n (by omega)
  have big := exp_room (w/8) (by omega)
  have hb := (Nat.digits_length_le_iff (by decide : 1 < (2:ℕ)) (m+a n)).mpr
    (show m+a n < 2^(w/8) by omega)
  rw [bin, if_neg (show m+a n ≠ 0 by omega), List.length_reverse]
  change 8 * _ ≤ w
  omega

theorem eventually_large (m : ℕ) : ∃ K, ∀ n > K, m < a n := by
  have f (x : ℕ) : ∃ j, (∃ i, a (i+1) = x) → a (j+1) = x := by
    by_cases h : ∃ i, a (i+1) = x
    · obtain ⟨i,e⟩ := h
      exact ⟨i, fun _ => e⟩
    exact ⟨0, fun e => (h e).elim⟩
  choose t ht using f
  refine ⟨(range (m+1)).sup t + 1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    by_contra! h
    have e := le_sup (f := t) (mem_range.mpr (show a (n+1) < m+1 by omega))
    exact a_ne_of_lt (show t (a (n+1)) < n by omega) (ht _ ⟨n,rfl⟩)

theorem part_small {x : ℕ} {b t : List ℕ} (e : bin x = b ++ t) :
    Nat.ofDigits 2 t.reverse < 2 ^ t.length := by
  rw [← List.length_reverse (as := t)]
  apply Nat.ofDigits_lt_base_pow_length (by decide)
  intro i hi
  have a' : i ∈ bin x := by rw [e]; exact List.mem_append_right _ (List.mem_reverse.mp hi)
  by_cases x0 : x = 0
  · simp [bin,x0] at a'
    omega
  rw [bin,if_neg x0] at a'
  exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp a')

/-- Exact two-point inverse of p ↦ (q-1)p + tail, for 0 ≤ tail < q.
Only a zero residue can supply a second root. -/
theorem inverse {q p tail c : ℕ} (hq : 2 ≤ q) (ht : tail < q)
    (hc : c = (q-1)*p + tail) :
    p = c / (q-1) ∨ (p+1 = c / (q-1) ∧ c % (q-1) = 0) := by
  rw [hc,Nat.mul_add_div (by omega)]
  by_cases h : tail < q-1
  · left
    rw [Nat.div_eq_of_lt h,Nat.add_zero]
  right
  rw [show tail = q-1 by omega,Nat.div_self (by omega),add_comm ((q-1)*p),
    Nat.add_mul_mod_self_left,Nat.mod_self]
  exact ⟨rfl,rfl⟩

theorem recover {x m : ℕ} {u b t : List ℕ} (hm : 0 < m) (hx : m < x)
    (e : bin x = b ++ t) (f : bin (m+x) = u ++ b) :
    0 < t.length ∧ m ≤ 2^b.length * Nat.ofDigits 2 u.reverse ∧
    let c := 2^b.length * Nat.ofDigits 2 u.reverse - m
    let D := 2^t.length - 1
    x = c + c/D ∨ (x+1 = c + c/D ∧ c%D = 0) := by
  have a' := append_value e
  have g := append_value f
  have pos : 0 < t.length := by
    by_contra! z
    have et : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [et,List.append_nil] at e
    subst b
    rw [value_bin] at g
    have y := lt_pow_bin x
    by_cases h : Nat.ofDigits 2 u.reverse = 0
    · rw [h,mul_zero] at g
      omega
    have h' := Nat.mul_le_mul_left (2^(bin x).length)
      (show 1 ≤ Nat.ofDigits 2 u.reverse by omega)
    omega
  have hq : 2 ≤ 2^t.length := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos
  let c := 2^b.length * Nat.ofDigits 2 u.reverse - m
  have w : 2^t.length * Nat.ofDigits 2 b.reverse =
      (2^t.length-1)*Nat.ofDigits 2 b.reverse + Nat.ofDigits 2 b.reverse := by
    rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hc : c = (2^t.length-1)*Nat.ofDigits 2 b.reverse + Nat.ofDigits 2 t.reverse := by
    unfold c
    omega
  refine ⟨pos,by omega,?_⟩
  have s : x = c + Nat.ofDigits 2 b.reverse := by omega
  change x = c + c/(2^t.length-1) ∨ (x+1 = c + c/(2^t.length-1) ∧ c%(2^t.length-1) = 0)
  rcases inverse hq (part_small e) hc with h|⟨h,v⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega,v⟩

theorem cut {m x : ℕ} {s w b t : List ℕ} (hm : 0 < m)
    (e : bin x = b ++ t) (h : s ++ bin (m+x) = w ++ b) :
    ∃ u, w = s ++ u ∧ bin (m+x) = u ++ b := by
  rcases List.append_eq_append_iff.mp h with ⟨u,h₁,h₂⟩|⟨u,h₁,h₂⟩
  · exact ⟨u,h₁,h₂⟩
  have f := append_value e
  have g : Nat.ofDigits 2 b.reverse = m+x + 2^(bin (m+x)).length * Nat.ofDigits 2 u.reverse := by
    rw [h₂, List.reverse_append, Nat.ofDigits_append, List.length_reverse, value_bin]
  have ht := Nat.le_mul_of_pos_left (Nat.ofDigits 2 b.reverse) (show 0 < 2^t.length by positivity)
  omega

theorem monotone_text (i j : ℕ) (hi : i ≤ j) :
    ((pre i).flatMap bin).IsPrefix ((pre j).flatMap bin) := by
  induction j, hi using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ j _ ih =>
    rw [pre,List.flatMap_append]
    exact ih.trans (List.prefix_append _ _)

/-- Absence forces every smaller positive complement to have been used. -/
theorem shield {y n : ℕ} (h : ¬ (bin y).IsInfix ((pre n).flatMap bin)) :
    ∀ i, 0 < i → i ≤ n → ∀ v, 0 < v → v < a i →
      v + (pre i).foldr max 0 = y → v ∈ pre i := by
  intro i hp hi v hv hs e
  by_contra f
  subst y
  exact h ((forced hp hv hs f).trans (monotone_text i n hi).isInfix)

/- Quantitative bound for the first test across all possible histories. -/
theorem spaced {p D h i j m : ℕ} (hs : p*D < 2*p*h)
    (a : m ≤ p*i) (b : m ≤ p*j)
    (aa : p*D ≤ 2*(p*i - m)) (bb : p*j - m ≤ p*D) :
    j < i+h := by
  by_contra! f
  have g := Nat.mul_le_mul_left p f
  rw [mul_add] at g
  rw [mul_assoc] at hs
  omega

theorem single_extra {p D i j m : ℕ} (hc : D.Coprime p)
    (a : m ≤ p*i) (_b : m ≤ p*j)
    (di : (p*i-m)%D = 0) (dj : (p*j-m)%D = 0)
    (near : j < i+D) : j ≤ i := by
  have dv : D ∣ p*(j-i) := by
    rw [Nat.mul_sub,show p*j-p*i = (p*j-m)-(p*i-m) by omega]
    exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero dj) (Nat.dvd_of_mod_eq_zero di)
  have v := hc.dvd_of_dvd_mul_left dv
  by_contra! e
  have w := Nat.le_of_dvd (show 0 < j-i by omega) v
  omega

/-- A fixed width, over *all* possible old words. One column per suffix
value and a single extra location shared by all the two-root cases. -/
theorem compressed_count {p D h m : ℕ} (_hp : 0 < p) (hd : h ≤ D) (hc : D.Coprime p)
    (hs : p*D < 2*p*h) (S : Finset ℕ)
    (all : ∀ x ∈ S, ∃ i, m ≤ p*i ∧ p*D ≤ 2*(p*i-m) ∧ p*i-m ≤ p*D ∧
        (x = (p*i-m) + (p*i-m)/D ∨
          (x+1 = (p*i-m) + (p*i-m)/D ∧ (p*i-m)%D = 0))) :
    S.card ≤ h+1 := by
  classical
  by_cases ne : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  choose f af lf uf vf using all
  let F (x : ℕ) := if hx : x ∈ S then f x hx else 0
  have facts (x : ℕ) (hx : x ∈ S) : m ≤ p*F x ∧ p*D ≤ 2*(p*F x-m) ∧ p*F x-m ≤ p*D ∧
        (x = (p*F x-m) + (p*F x-m)/D ∨
          (x+1 = (p*F x-m) + (p*F x-m)/D ∧ (p*F x-m)%D = 0)) := by
    rw [show F x = f x hx by simp [F,hx]]
    exact ⟨af x hx,lf x hx,uf x hx,vf x hx⟩
  have near (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) : F y < F x + h :=
    spaced hs (facts x hx).1 (facts y hy).1 (facts x hx).2.1 (facts y hy).2.2.1
  obtain ⟨a,ha,low⟩ := exists_min_image S F ne
  let G (x : ℕ) := if x = (p*F x-m) + (p*F x-m)/D then F x else F a+h
  suffices S.card ≤ (Ico (F a) (F a + (h+1))).card by simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using this
  apply card_le_card_of_injOn G
  · intro x hx
    have i := near a x ha hx
    have j := low x hx
    unfold G
    apply mem_Ico.mpr
    split <;> omega
  · intro x hx y hy e
    have i := near a x ha hx
    have j := near a y ha hy
    unfold G at e
    split_ifs at e with ex ey ey
    · rw [e] at ex
      exact ex.trans ey.symm
    · omega
    · omega
    · obtain ⟨ex',dx⟩ := (facts x hx).2.2.2.resolve_left ex
      obtain ⟨ey',dy⟩ := (facts y hy).2.2.2.resolve_left ey
      have xy := single_extra hc (facts x hx).1 (facts y hy).1 dx dy
        ((near x y hx hy).trans_le (Nat.add_le_add_left hd _))
      have yx := single_extra hc (facts y hy).1 (facts x hx).1 dy dx
        ((near y x hy hx).trans_le (Nat.add_le_add_left hd _))
      rw [le_antisymm yx xy] at ex'
      omega

theorem interval_cost {p q x : ℕ} (hq : 2 ≤ q) (lo : p*q ≤ 2*x) (hi : x < p*q) :
    p*(q-1) ≤ 2*(x-x/q) ∧ (x-x/q) ≤ p*(q-1) := by
  have eq := Nat.div_add_mod x q
  have bound := Nat.mod_lt x (show 0 < q by omega)
  have a' : x/q < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi
  have lim := Nat.mul_le_mul_left q (show x/q+1 ≤ p by omega)
  rw [Nat.mul_add,Nat.mul_one,mul_comm q p] at lim
  have l := Nat.mul_le_mul_left (q-1) a'.le
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul,mul_comm q p] at l
  rw [Nat.mul_sub,Nat.mul_one]
  constructor
  · by_cases t : 2*(x/q) ≤ p
    · have a := Nat.le_mul_of_pos_right p (show 0 < q by omega)
      omega
    have v := Nat.mul_le_mul_left (q-1) (show p ≤ 2*(x/q) by omega)
    rw [Nat.sub_mul,one_mul,mul_comm q p,Nat.sub_mul,one_mul,← mul_assoc,
      mul_comm q 2,mul_assoc] at v
    have u := Nat.le_mul_of_pos_right p (show 0 < q by omega)
    omega
  · have v := Nat.mul_le_mul_left (q-1) (show x/q+1 ≤ p by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,one_mul,Nat.sub_mul,one_mul,mul_comm q p] at v
    have u := Nat.le_mul_of_pos_right p (show 0 < q by omega)
    omega

/-- At most 2^r+1 distinct (k+r+1)-bit values can participate at width k
for a prescribed offset, even if each has its own artificial history. -/
theorem width_cap (m k r : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (cross : ∀ x ∈ S, m < x ∧ ∃ u b t : List ℕ, b.length = k ∧ t.length = r+1 ∧
      bin x = b ++ t ∧ bin (m+x) = u ++ b) :
    S.card ≤ 2^r+1 := by
  let q := 2^(r+1)
  let p := 2^k
  have qeq : q = 2^r*2 := pow_succ _ _
  have h : 0 < 2^r := by positivity
  have hp : 0 < p := by unfold p; positivity
  have hq : 2 ≤ q := by omega
  have odd : Odd (q-1) := ⟨2^r-1,by omega⟩
  have gcd : (q-1).Coprime p := (Nat.coprime_two_left.mpr odd).symm.pow_right k
  have hs : p*(q-1) < 2*p*2^r := by
    rw [mul_comm 2 p,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp
  apply compressed_count hp (by omega : 2^r ≤ q-1) gcd hs S
  intro x hx
  obtain ⟨xm,u,b,t,e,f,a',b'⟩ := cross x hx
  have l : (bin x).length = k+(r+1) := by rw [a',List.length_append,e,f]
  have hi := lt_pow_bin x
  rw [l,pow_add] at hi
  have lo : 2^(k+r) ≤ x := by
    by_contra! z
    have y := (Nat.digits_length_le_iff (by decide : 1 < (2:ℕ)) x).mpr z
    rw [bin,if_neg (by omega : x ≠ 0),List.length_reverse] at l
    omega
  have le : p*q ≤ 2*x := by
    unfold p q
    rw [← pow_add,← add_assoc,pow_succ]
    omega
  obtain ⟨_,mul,roots⟩ := recover hm xm a' b'
  rw [e] at mul
  rw [e,f] at roots
  have div : x/q = Nat.ofDigits 2 b.reverse := by
    have v := append_value a'
    rw [f] at v
    have z := part_small a'
    rw [f] at z
    rw [v,Nat.add_mul_div_left _ _ (by omega : 0 < q),Nat.div_eq_of_lt z,zero_add]
  have val := append_value b'
  rw [e] at val
  have cost : p * Nat.ofDigits 2 u.reverse - m = x-x/q := by
    rw [div]
    unfold p
    omega
  obtain ⟨a₁,a₂⟩ := interval_cost hq le hi
  exact ⟨_,mul,by rw [cost]; exact a₁,by rw [cost]; exact a₂,roots⟩

/-- In the first-occurrence test, each cut width yields at most two adjacent
candidates from the numeric suffix. Only records surviving all probes are tested. -/
def H1 : Prop := ∀ m : ℕ, 20 < m → ∃ K : ℕ, ∀ n > K,
    (pre n).foldr max 0 < a n →
    (∀ i, 0 < i → i ≤ n → ∀ v, 0 < v → v < a i →
      v + (pre i).foldr max 0 = m + a n → v ∈ pre i) →
    ∀ (k : ℕ) (u : List ℕ), 0 < k → k < (bin (a n)).length →
      u.IsSuffix ((pre n).flatMap bin) → u.length + k = (bin (m+a n)).length →
      m ≤ 2^k * Nat.ofDigits 2 u.reverse →
      let c := 2^k * Nat.ofDigits 2 u.reverse - m
      let D := 2^((bin (a n)).length-k) - 1
      (a n = c + c/D ∨ (a n+1 = c + c/D ∧ c%D = 0)) →
      (bin (m+a n)).IsInfix ((pre n).flatMap bin)

/-- A long gap after an early complete copy admits at least one forward step.
The new start may overlap that copy and need not yet be in the second half. -/
def H2 : Prop := ∀ m : ℕ, 20 < m → ∃ K : ℕ, ∀ n > K,
    (pre n).foldr max 0 < a n →
    ∀ p u b z t : List ℕ, bin (a n) = b ++ t → b ≠ [] → t ≠ [] →
      bin (m+a n) = u ++ b →
      (pre n).flatMap bin = p ++ (u ++ b) ++ z ++ u →
      2*p.length + 2 ≤ ((pre n).flatMap bin).length →
      ((pre n).flatMap bin).length ≤ 4*z.length →
      (u ++ b).IsInfix (((u ++ b) ++ z ++ u).drop 1)

theorem rightmost {w y : List ℕ} (hy : 0 < y.length) (hit : y.IsInfix w) :
    ∃ p v : List ℕ, p ++ y ++ v = w ∧ ¬ y.IsInfix ((y ++ v).drop 1) := by
  classical
  have some_len : ∃ k, ∃ p v : List ℕ, p ++ y ++ v = w ∧ v.length = k := by
    obtain ⟨p,v,h⟩ := hit
    exact ⟨_,p,v,h,rfl⟩
  obtain ⟨p,v,e,f⟩ := Nat.find_spec some_len
  refine ⟨p,v,e,?_⟩
  rintro ⟨s,t,h⟩
  let d := (y ++ v).take 1
  have eq : d ++ (s ++ y ++ t) = y ++ v := by rw [h]; exact List.take_append_drop _ _
  have lt : t.length < v.length := by
    have lens := congrArg List.length h
    simp only [List.length_append,List.length_drop] at lens
    omega
  have later : (p ++ d ++ s) ++ y ++ t = w := by
    calc
      _ = p ++ (d ++ (s ++ y ++ t)) := by simp only [List.append_assoc]
      _ = w := by rw [eq,← List.append_assoc,e]
  exact (Nat.find_min some_len (lt.trans_eq f)) ⟨_,_,later,rfl⟩

theorem suffix_split {p v s u : List ℕ}
    (e : p ++ v = s ++ u) (h : u.length < v.length) : ∃ z, v = z ++ u := by
  rcases List.append_eq_append_iff.mp e with ⟨z,_,f⟩|⟨z,_,f⟩
  · exact ⟨z,f⟩
  · rw [f,List.length_append] at h
    omega

theorem late {w p y v : List ℕ} (e : p ++ y ++ v = w) (h : w.length/2 ≤ p.length) :
    y.IsInfix (w.drop (w.length/2)) := by
  refine ⟨p.drop (w.length/2),v,?_⟩
  subst w
  rw [List.append_assoc p y] at h ⊢
  rw [List.drop_append_of_le_length h, List.append_assoc]

theorem main : H1 → H2 → OMA.R_oeis_a357449_R1_H2_R1.H2 := by
  intro fresh step m hm
  obtain ⟨K₁,h₁⟩ := fresh m hm
  obtain ⟨K₂,h₂⟩ := step m hm
  obtain ⟨K₃,h₃⟩ := eventually_large m
  refine ⟨K₁ + K₂ + K₃ + m + 128, ?_⟩
  intro n hn recN s b t e hb h
  have hx := h₃ n (by omega)
  obtain ⟨u,ws,f⟩ := cut (by omega : 0 < m) e h
  obtain ⟨ht,hmul,roots⟩ := recover (by omega : 0 < m) hx e f
  have old : (bin (m+a n)).IsInfix ((pre n).flatMap bin) := by
    by_contra miss
    apply miss
    have de : (bin (a n)).length = b.length + t.length := by rw [e,List.length_append]
    have fe : (bin (m+a n)).length = u.length + b.length := by rw [f,List.length_append]
    apply h₁ n (by omega) recN (shield miss) b.length u (List.length_pos_iff.mpr hb)
      (by omega) ⟨s,ws.symm⟩ fe.symm hmul
    rw [show (bin (a n)).length - b.length = t.length by omega]
    exact roots
  obtain ⟨p,v,eq,last⟩ := rightmost (bin_pos _) old
  by_cases l : ((pre n).flatMap bin).length/2 ≤ p.length
  · exact late eq l
  have size := room (m := m) (n := n) (by omega) (by omega) (by omega)
  have len := congrArg List.length eq
  rw [List.length_append,List.length_append] at len
  have fe : (bin (m+a n)).length = u.length + b.length := by rw [f,List.length_append]
  obtain ⟨z,rfl⟩ := suffix_split (eq.trans ws) (by omega)
  rw [List.length_append (as := z)] at len
  rw [f] at eq last
  rw [← List.append_assoc] at eq
  have more := h₂ n (by omega) recN p u b z t e hb (List.length_pos_iff.mp ht) f
    eq.symm (by omega) (by omega)
  exact (last (by simpa only [List.append_assoc] using more)).elim



end OMA.R_oeis_a357449_R1_H2_R1_H2_R1
