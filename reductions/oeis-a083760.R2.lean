import OMAStatements.S_oeis_a083760

-- Reduction oeis-a083760.R2 of A083760: Rearrangement of even numbers such that concatenation of terms beginning with the first with a 1 as the least significant digit is
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a083760_R2

open OMA.S_oeis_a083760
open Finset

-- At the prefix C j, try the first k+1 unused positive evens x, ordered
-- by size. At most j+1 evens have been used, hence the finite range below.
-- U tests x. V tests m after x, whether or not x is chosen. Retain both
-- if neither has a factor from 2 through its own cube root. Let B be the
-- total number of retained pairs (j,x) on a half-open interval [n,N).
--
-- H1 asks for a single interval beating 36 times the number of smaller
-- evens still missing at n. If there are none, a single pair will do.
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
  let C (j : ℕ) := concatList (seqRev j).reverse
  let U (j x : ℕ) := 10 * concat10 (C j) x + 1
  let V (j x : ℕ) := 10 * concat10 (concat10 (C j) x) m + 1
  let S (j : ℕ) :=
    let k := (Nat.digits 10 (10 * C j + 1)).length / 16
    (range (2 * (j + 2 + k) + 1)).filter (fun x =>
      0 < x ∧ Even x ∧ x ∉ seqRev j ∧
      U j x < (U j x).minFac ^ 3 ∧ V j x < (V j x).minFac ^ 3 ∧
      ((range x).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev j)).card ≤ k)
  ∃ n N : ℕ, 36 * ((range m).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev n)).card <
    (∑ j ∈ Ico n N, (S j).card)

-- Bound the total number of intermediate divisors of U by 4B/9
-- eventually for each fixed start. Include the square-root endpoint.
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
  let C (j : ℕ) := concatList (seqRev j).reverse
  let U (j x : ℕ) := 10 * concat10 (C j) x + 1
  let V (j x : ℕ) := 10 * concat10 (concat10 (C j) x) m + 1
  let S (j : ℕ) :=
    let k := (Nat.digits 10 (10 * C j + 1)).length / 16
    (range (2 * (j + 2 + k) + 1)).filter (fun x =>
      0 < x ∧ Even x ∧ x ∉ seqRev j ∧
      U j x < (U j x).minFac ^ 3 ∧ V j x < (V j x).minFac ^ 3 ∧
      ((range x).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev j)).card ≤ k)
  let D (t : ℕ) := (t.divisors.filter (fun d => t < d ^ 3 ∧ d ^ 2 ≤ t)).card
  ∀ n : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    9 * (∑ j ∈ Ico n N, ∑ x ∈ S j, D (U j x)) ≤
      4 * (∑ j ∈ Ico n N, (S j).card)

-- Bound the corresponding divisor sum for V, independently.
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
  let C (j : ℕ) := concatList (seqRev j).reverse
  let U (j x : ℕ) := 10 * concat10 (C j) x + 1
  let V (j x : ℕ) := 10 * concat10 (concat10 (C j) x) m + 1
  let S (j : ℕ) :=
    let k := (Nat.digits 10 (10 * C j + 1)).length / 16
    (range (2 * (j + 2 + k) + 1)).filter (fun x =>
      0 < x ∧ Even x ∧ x ∉ seqRev j ∧
      U j x < (U j x).minFac ^ 3 ∧ V j x < (V j x).minFac ^ 3 ∧
      ((range x).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev j)).card ≤ k)
  let D (t : ℕ) := (t.divisors.filter (fun d => t < d ^ 3 ∧ d ^ 2 ≤ t)).card
  ∀ n : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    9 * (∑ j ∈ Ico n N, ∑ x ∈ S j, D (V j x)) ≤
      4 * (∑ j ∈ Ico n N, (S j).card)

-- Bound the number of triples (j,x,y) with y an earlier unused even
-- surviving the first filter. Count all such y, even composite trials.
def H4 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
  let C (j : ℕ) := concatList (seqRev j).reverse
  let U (j x : ℕ) := 10 * concat10 (C j) x + 1
  let V (j x : ℕ) := 10 * concat10 (concat10 (C j) x) m + 1
  let S (j : ℕ) :=
    let k := (Nat.digits 10 (10 * C j + 1)).length / 16
    (range (2 * (j + 2 + k) + 1)).filter (fun x =>
      0 < x ∧ Even x ∧ x ∉ seqRev j ∧
      U j x < (U j x).minFac ^ 3 ∧ V j x < (V j x).minFac ^ 3 ∧
      ((range x).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev j)).card ≤ k)
  let E (j x : ℕ) := ((range x).filter (fun y =>
    0 < y ∧ Even y ∧ y ∉ seqRev j ∧ U j y < (U j y).minFac ^ 3)).card
  ∀ n : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    12 * (∑ j ∈ Ico n N, ∑ x ∈ S j, E j x) ≤
      (∑ j ∈ Ico n N, (S j).card)

-- List recursion and persistence follow the argument of @thatoneguy006
-- in oeis-a083760.R1. No hypothesis of that reduction is needed here.
lemma cons_rule (j : ℕ) : seqRev (j+1) = a (j+1) :: seqRev j := by
  rw [a, seqRev]
  rfl

lemma member {i j : ℕ} (h : i ≤ j) : a i ∈ seqRev j := by
  induction j, h using Nat.le_induction with
  | base =>
    cases i with
    | zero => exact List.mem_singleton.mpr (show a 0 = a 0 from rfl)
    | succ i => rw [cons_rule]; exact List.mem_cons.mpr (.inl rfl)
  | succ j _ ih => rw [cons_rule]; exact List.mem_cons.mpr (.inr ih)

lemma lost {m : ℕ} (hm : 0 < m) (he : Even m)
    (unseen : ∀ i, a i ≠ m) (j : ℕ)
    (hp : Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) m + 1)) :
    0 < a (j+1) ∧ Even (a (j+1)) ∧ a (j+1) < m ∧ a (j+1) ∉ seqRev j := by
  have nonmem (i : ℕ) : m ∉ seqRev i := by
    induction i with
    | zero =>
      change m ∉ [a 0]
      simp [Ne.symm (unseen 0)]
    | succ i ih =>
      rw [cons_rule]
      simp [Ne.symm (unseen (i+1)), ih]
  let S : Set ℕ := {x | 0 < x ∧ Even x ∧ x ∉ seqRev j ∧
    Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) x + 1)}
  have hs : m ∈ S := ⟨hm,he,nonmem j,hp⟩
  have hb : a (j+1) ∈ S := Nat.sInf_mem ⟨m,hs⟩
  have le : a (j+1) ≤ m := Nat.sInf_le hs
  exact ⟨hb.1, hb.2.1, lt_of_le_of_ne le (unseen _), hb.2.2.1⟩

lemma keep {n j y : ℕ} (le : n ≤ j) (mem : y ∈ seqRev n) : y ∈ seqRev j := by
  induction j, le using Nat.le_induction with
  | base => exact mem
  | succ j _ ih => rw [cons_rule]; exact List.mem_cons.mpr (.inr ih)

-- Each lost prime trial uses a different smaller even that was missing at n.
lemma budget {m n : ℕ} (hm : 0 < m) (he : Even m)
    (unseen : ∀ i, a i ≠ m) (s : Finset ℕ)
    (hs : ∀ j ∈ s, n ≤ j ∧ Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) m + 1)) :
    s.card ≤ ((range m).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev n)).card := by
  have good (j : ℕ) (hj : j ∈ s) := lost hm he unseen j (hs j hj).2
  have sep (i j : ℕ) (hj : j ∈ s) (lt : i < j)
      (eq : a (i+1) = a (j+1)) : False :=
    (good j hj).2.2.2 (eq ▸ member (show i + 1 ≤ j from lt))
  refine Finset.card_le_card_of_injOn (fun i => a (i+1)) ?_ ?_
  · intro j hj
    have ⟨hp, ev, lt, fresh⟩ := good j hj
    exact mem_filter.mpr ⟨mem_range.mpr lt, hp, ev, fun h => fresh (keep (hs j hj).1 h)⟩
  · intro i hi j hj eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (sep i j hj lt eq).elim
    · rfl
    · exact (sep j i hi gt eq.symm).elim

-- The cube-root filter and a separate divisor interval cover all composites.
lemma sift_prime {t : ℕ} (h : 1 < t) (rough : t < t.minFac ^ 3)
    (free : (t.divisors.filter (fun d => t < d ^ 3 ∧ d ^ 2 ≤ t)).card = 0) :
    Nat.Prime t := by
  by_contra bad
  have mem : t.minFac ∈ t.divisors.filter (fun d => t < d ^ 3 ∧ d ^ 2 ≤ t) := by
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, by omega⟩,
      rough, Nat.minFac_sq_le_self (by omega) bad⟩
  exact (card_pos.mpr ⟨_,mem⟩).ne' free

lemma prime_sift {t : ℕ} (ht : Nat.Prime t) : t < t.minFac ^ 3 := by
  rw [ht.minFac_eq]
  have h := ht.two_le
  nlinarith [Nat.mul_le_mul_left (t*t) h]

-- An earlier eligible y would have passed the first cube-root filter.
lemma first {j x : ℕ} (hx : 0 < x) (ex : Even x) (fresh : x ∉ seqRev j)
    (hp : Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) x + 1))
    (hprev : ((range x).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev j ∧
      let u := 10 * concat10 (concatList (seqRev j).reverse) y + 1
      u < u.minFac ^ 3)).card = 0) : a (j+1) = x := by
  let S : Set ℕ := {y | 0 < y ∧ Even y ∧ y ∉ seqRev j ∧
    Nat.Prime (10 * concat10 (concatList (seqRev j).reverse) y + 1)}
  have hs : x ∈ S := ⟨hx,ex,fresh,hp⟩
  have ha : a (j+1) ∈ S := Nat.sInf_mem ⟨x,hs⟩
  apply Nat.le_antisymm (Nat.sInf_le hs)
  by_contra! lt
  apply (card_pos.mpr ⟨a (j+1), mem_filter.mpr
    ⟨mem_range.mpr lt, ha.1, ha.2.1, ha.2.2.1, prime_sift ha.2.2.2⟩⟩).ne' hprev

lemma extend (j : ℕ) :
    concatList (seqRev (j+1)).reverse =
      concat10 (concatList (seqRev j).reverse) (a (j+1)) := by
  rw [cons_rule, List.reverse_cons]
  simp [concatList]

-- Charge each retained pair to a divisor or a competitor. Any pair
-- left over has x equal to the actual next choice, so there is at most
-- one at this stage, and m passes the test one stage later.
lemma row (m j : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ x ∈ s, 0 < x ∧ Even x ∧ x ∉ seqRev j ∧
      (let u := 10 * concat10 (concatList (seqRev j).reverse) x + 1
       u < u.minFac ^ 3) ∧
      (let v := 10 * concat10 (concat10 (concatList (seqRev j).reverse) x) m + 1
       v < v.minFac ^ 3)) :
  let C (j : ℕ) := concatList (seqRev j).reverse
  let U (j x : ℕ) := 10 * concat10 (C j) x + 1
  let V (j x : ℕ) := 10 * concat10 (concat10 (C j) x) m + 1
  let D (t : ℕ) := (t.divisors.filter (fun d => t < d ^ 3 ∧ d ^ 2 ≤ t)).card
  let E (j x : ℕ) := ((range x).filter (fun y =>
    0 < y ∧ Even y ∧ y ∉ seqRev j ∧ U j y < (U j y).minFac ^ 3)).card
  s.card ≤ (∑ x ∈ s, D (U j x)) + (∑ x ∈ s, D (V j x)) +
    (∑ x ∈ s, E j x) + if Nat.Prime (U (j+1) m) then 1 else 0 := by
  intro C U V D E
  let b := if Nat.Prime (U (j+1) m) then 1 else 0
  have charge (x : ℕ) (hx : x ∈ s) :
      1 ≤ D (U j x) + D (V j x) + E j x + (if x = a (j+1) then b else 0) := by
    obtain ⟨px, ex, fresh, ru, rv⟩ := hs x hx
    by_cases hu : D (U j x) = 0
    · by_cases hv : D (V j x) = 0
      · by_cases he : E j x = 0
        · have pu : Nat.Prime (U j x) :=
            sift_prime (by unfold U concat10; omega) ru hu
          have pv : Nat.Prime (V j x) :=
            sift_prime (by unfold V concat10; omega) rv hv
          have firstx := first px ex fresh pu he
          have nextp : Nat.Prime (U (j+1) m) := by
            unfold U C
            rw [extend, firstx]
            exact pv
          have hb : b = 1 := if_pos nextp
          rw [if_pos firstx.symm, hb]
          omega
        · omega
      · omega
    · omega
  have total := sum_le_sum charge
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_ite_eq'] at total
  exact total.trans (Nat.add_le_add_left (by split <;> simp [b]) _)

-- Sum the charges and use the injection for the remaining trials.
lemma bound {m : ℕ} (hm : 0 < m) (he : Even m)
    (unseen : ∀ i, a i ≠ m) (n N : ℕ) :
  let C (j : ℕ) := concatList (seqRev j).reverse
  let U (j x : ℕ) := 10 * concat10 (C j) x + 1
  let V (j x : ℕ) := 10 * concat10 (concat10 (C j) x) m + 1
  let S (j : ℕ) :=
    let k := (Nat.digits 10 (10 * C j + 1)).length / 16
    (range (2 * (j + 2 + k) + 1)).filter (fun x =>
      0 < x ∧ Even x ∧ x ∉ seqRev j ∧
      U j x < (U j x).minFac ^ 3 ∧ V j x < (V j x).minFac ^ 3 ∧
      ((range x).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev j)).card ≤ k)
  let D (t : ℕ) := (t.divisors.filter (fun d => t < d ^ 3 ∧ d ^ 2 ≤ t)).card
  let E (j x : ℕ) := ((range x).filter (fun y =>
    0 < y ∧ Even y ∧ y ∉ seqRev j ∧ U j y < (U j y).minFac ^ 3)).card
  (∑ j ∈ Ico n N, (S j).card) ≤
    (∑ j ∈ Ico n N, ∑ x ∈ S j, D (U j x)) +
    (∑ j ∈ Ico n N, ∑ x ∈ S j, D (V j x)) +
    (∑ j ∈ Ico n N, ∑ x ∈ S j, E j x) + ((range m).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev n)).card := by
  intro C U V S D E
  have each (j : ℕ) (_ : j ∈ Ico n N) :
      (S j).card ≤ (∑ x ∈ S j, D (U j x)) + (∑ x ∈ S j, D (V j x)) +
        (∑ x ∈ S j, E j x) + if Nat.Prime (U (j+1) m) then 1 else 0 := by
    apply row m j hm (S j)
    intro x hx
    obtain ⟨_,pos,ev,fr,f,g,_⟩ := mem_filter.mp hx
    exact ⟨pos,ev,fr,f,g⟩
  have total := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← card_filter] at total
  apply total.trans
  apply Nat.add_le_add_left
  let s := (Ico n N).filter (fun j => Nat.Prime (U (j+1) m))
  have inj : Function.Injective (fun j : ℕ => j+1) := by intro i j eq; exact Nat.succ.inj eq
  rw [← card_image_of_injective s inj]
  apply budget hm he unseen
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hnj := (mem_Ico.mp (mem_filter.mp hj).1).1
  exact ⟨le_trans hnj (Nat.le_succ _), (mem_filter.mp hj).2⟩

-- The three charges account for at most 4/9 + 4/9 + 1/12 = 35/36
-- of B. Enlarge the right endpoint to make all three estimates apply.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a083760.main := by
  intro many left right earlier m hm he
  by_contra! unseen
  let C (j : ℕ) := concatList (seqRev j).reverse
  let U (j x : ℕ) := 10 * concat10 (C j) x + 1
  let V (j x : ℕ) := 10 * concat10 (concat10 (C j) x) m + 1
  let S (j : ℕ) :=
    let k := (Nat.digits 10 (10 * C j + 1)).length / 16
    (range (2 * (j + 2 + k) + 1)).filter (fun x =>
      0 < x ∧ Even x ∧ x ∉ seqRev j ∧
      U j x < (U j x).minFac ^ 3 ∧ V j x < (V j x).minFac ^ 3 ∧
      ((range x).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev j)).card ≤ k)
  let D (t : ℕ) := (t.divisors.filter (fun d => t < d ^ 3 ∧ d ^ 2 ≤ t)).card
  let E (j x : ℕ) := ((range x).filter (fun y =>
    0 < y ∧ Even y ∧ y ∉ seqRev j ∧ U j y < (U j y).minFac ^ 3)).card
  obtain ⟨n, K, hn⟩ := many m hm he
  obtain ⟨l, hl⟩ := left m hm he n
  obtain ⟨r, hr⟩ := right m hm he n
  obtain ⟨e, hc⟩ := earlier m hm he n
  let N := K + l + r + e
  have lot : 36 * ((range m).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev n)).card <
      (∑ j ∈ Ico n N, (S j).card) := by
    apply hn.trans_le
    apply sum_le_sum_of_subset
    intro i hi
    have h := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨h.1, h.2.trans_le (by unfold N; omega)⟩
  have dl : 9 * (∑ j ∈ Ico n N, ∑ x ∈ S j, D (U j x)) ≤
      4 * (∑ j ∈ Ico n N, (S j).card) := hl N (by unfold N; omega)
  have dr : 9 * (∑ j ∈ Ico n N, ∑ x ∈ S j, D (V j x)) ≤
      4 * (∑ j ∈ Ico n N, (S j).card) := hr N (by unfold N; omega)
  have dc : 12 * (∑ j ∈ Ico n N, ∑ x ∈ S j, E j x) ≤
      (∑ j ∈ Ico n N, (S j).card) := hc N (by unfold N; omega)
  have b : (∑ j ∈ Ico n N, (S j).card) ≤
      (∑ j ∈ Ico n N, ∑ x ∈ S j, D (U j x)) +
      (∑ j ∈ Ico n N, ∑ x ∈ S j, D (V j x)) +
      (∑ j ∈ Ico n N, ∑ x ∈ S j, E j x) + ((range m).filter (fun y => 0 < y ∧ Even y ∧ y ∉ seqRev n)).card := bound hm he unseen n N
  omega

end OMA.R_oeis_a083760_R2
