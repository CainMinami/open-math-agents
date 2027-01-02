import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2
-- All-ones-grounded equal-length NP relation (`∀ n, R (1^n, 1^n) = true`, e.g. Clique /
-- monotone-yes graph problems) to short-code streaming gap with all-ones suffix tables.

/-!
# All-ones-grounded NP relation to short-code streaming gap

Given a polynomial-time equal-length NP relation `R` such that the all-ones pair
`(1^n, 1^n)` is always valid (`∀ n, R (1^n, 1^n) = true`) and deciding `∃ w, |w| = |x| ∧ R (x, w)`
is hard for `2^t`-padded polynomial-time deciders (`3 * |x| ≤ t^4`), define the code
evaluator `eval (c, a)` that outputs `c[i]` when `|c| = 2n`, `R (c[0..n), c[n..2n)) = true`,
and `i < 2n`, and outputs `true` otherwise. Every representable `2^n`-bit truth table is
therefore of the exact form `x ++ w ++ 1^(2^n - 2n)` with `R (x, w) = true` (including invalid
codes, which produce `1^(2^n)` via `R (1^n, 1^n) = true`). A `(2n+2)`-bit streaming machine
buffers the first `2n` bits via a unary countdown marker and flags any `false` bit in the
remaining suffix.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3

open ComplexityTheory

private def addrIdx (a : List Bool) : ℕ :=
  a.foldl (fun j b => 2 * j + cond b 1 0) 0

private lemma addrIdx_append_singleton (a : List Bool) (b : Bool) :
    addrIdx (a ++ [b]) = 2 * addrIdx a + cond b 1 0 := by
  simp [addrIdx]

private lemma addrIdx_lt (a : List Bool) : addrIdx a < 2 ^ a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [addrIdx]
  | append_singleton xs b ih =>
    rw [addrIdx_append_singleton, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

private def ofNatBE : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => ofNatBE n (k / 2) ++ [decide (k % 2 = 1)]

private lemma ofNatBE_length (n k : ℕ) : (ofNatBE n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [ofNatBE, ih]

private lemma addrIdx_ofNatBE (n k : ℕ) (hk : k < 2 ^ n) : addrIdx (ofNatBE n k) = k := by
  induction n generalizing k with
  | zero =>
    simp at hk
    subst hk
    rfl
  | succ n ih =>
    simp only [ofNatBE, addrIdx_append_singleton]
    have hdiv : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    rw [ih (k / 2) hdiv]
    by_cases hodd : k % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]; omega

private lemma two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  cases n with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ k ih => rw [pow_succ _ (k + 1)]; omega

private lemma two_mul_le_succ_pow4 (n : ℕ) : 2 * n ≤ (n + 1) ^ 4 := by
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private def onesEval (R : List Bool × List Bool → Bool) (p : List Bool × List Bool) : Bool :=
  let c := p.1
  let a := p.2
  let n := a.length
  let i := a.foldl (fun j b => 2 * j + cond b 1 0) 0
  if c.length = 2 * n ∧ R (c.take n, c.drop n) = true ∧ i < 2 * n then
    c.getD i false
  else true

private def onesTable (x w : List Bool) : List Bool :=
  (x ++ w) ++ List.replicate (2 ^ x.length - 2 * x.length) true

private lemma onesTable_length (x w : List Bool) (hw : w.length = x.length) :
    (onesTable x w).length = 2 ^ x.length := by
  unfold onesTable
  have h2 := two_mul_le_two_pow x.length
  simp only [List.length_append, hw, List.length_replicate]
  omega

private lemma onesTable_eval (R : List Bool × List Bool → Bool)
    (x w a : List Bool) (hw : w.length = x.length) (ha : a.length = x.length)
    (hR : R (x, w) = true) :
    onesEval R (x ++ w, a) = ((onesTable x w)[addrIdx a]?).getD false := by
  unfold onesEval onesTable
  change (if (x ++ w).length = 2 * a.length ∧
      R ((x ++ w).take a.length, (x ++ w).drop a.length) = true ∧ addrIdx a < 2 * a.length then
      (x ++ w).getD (addrIdx a) false else true) =
    (((x ++ w) ++ List.replicate (2 ^ x.length - 2 * x.length) true)[addrIdx a]?).getD false
  have hxw : (x ++ w).length = 2 * a.length := by rw [List.length_append, hw, ha]; omega
  have htk : (x ++ w).take a.length = x := by rw [ha, List.take_left' rfl]
  have hdr : (x ++ w).drop a.length = w := by rw [ha, List.drop_left' rfl]
  by_cases hi : addrIdx a < 2 * a.length
  · rw [if_pos ⟨hxw, by rw [htk, hdr]; exact hR, hi⟩, List.getElem?_append_left (by omega)]
    rw [List.getD_eq_getElem?_getD]
  · rw [if_neg (by intro h; exact hi h.2.2)]
    rw [List.getElem?_append_right (by omega)]
    have hlt : addrIdx a < 2 ^ a.length := addrIdx_lt a
    rw [ha] at hlt
    have hsub : addrIdx a - (x ++ w).length < 2 ^ x.length - 2 * x.length := by omega
    rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hsub)]
    simp

private lemma table_char (R : List Bool × List Bool → Bool)
    (hones : ∀ n, R (List.replicate n true, List.replicate n true) = true)
    (n : ℕ) (table : List Bool) (htlen : table.length = 2 ^ n) :
    (∃ c : List Bool, c.length ≤ (n + 1) ^ 4 ∧ ∀ a : List Bool, a.length = n →
        onesEval R (c, a) = (table[addrIdx a]?).getD false) ↔
      ∃ x w : List Bool, x.length = n ∧ w.length = n ∧ R (x, w) = true ∧ table = onesTable x w := by
  constructor
  · rintro ⟨c, _, hc⟩
    by_cases hvalid : c.length = 2 * n ∧ R (c.take n, c.drop n) = true
    · obtain ⟨hclen, hRc⟩ := hvalid
      let x := c.take n
      let w := c.drop n
      have hxlen : x.length = n := by simp [x, hclen]; omega
      have hwlen : w.length = n := by simp [w, hclen]; omega
      have hxw : x ++ w = c := List.take_append_drop n c
      refine ⟨x, w, hxlen, hwlen, hRc, ?_⟩
      apply List.ext_getElem
      · rw [htlen, onesTable_length x w (hwlen.trans hxlen.symm), hxlen]
      · intro i hi1 _
        have hi2 : i < 2 ^ n := by omega
        have heq := hc (ofNatBE n i) (ofNatBE_length n i)
        rw [addrIdx_ofNatBE n i hi2] at heq
        have hev := onesTable_eval R x w (ofNatBE n i) (hwlen.trans hxlen.symm)
          (by rw [ofNatBE_length, hxlen]) hRc
        rw [hxw, addrIdx_ofNatBE n i hi2] at hev
        have hget : (table[i]?).getD false = ((onesTable x w)[i]?).getD false := heq.symm.trans hev
        rw [List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem (by rw [onesTable_length x w (hwlen.trans hxlen.symm), hxlen]; exact hi2)] at hget
        exact hget
    · refine ⟨List.replicate n true, List.replicate n true, List.length_replicate,
        List.length_replicate, hones n, ?_⟩
      apply List.ext_getElem
      · rw [htlen, onesTable_length _ _ rfl, List.length_replicate]
      · intro i hi1 _
        have hi2 : i < 2 ^ n := by omega
        have heq := hc (ofNatBE n i) (ofNatBE_length n i)
        rw [addrIdx_ofNatBE n i hi2] at heq
        have htrue : onesEval R (c, ofNatBE n i) = true := by
          unfold onesEval
          dsimp only
          rw [ofNatBE_length]
          exact if_neg (fun h => hvalid ⟨h.1, h.2.1⟩)
        rw [htrue] at heq
        rw [List.getElem?_eq_getElem hi1] at heq
        have ht_i : table[i] = true := heq.symm
        have hrep : onesTable (List.replicate n true) (List.replicate n true) =
            List.replicate (2 ^ n) true := by
          unfold onesTable
          rw [List.length_replicate]
          have h2 := two_mul_le_two_pow n
          rw [← List.replicate_add, ← List.replicate_add]
          congr 1; omega
        simp [ht_i, hrep]
  · rintro ⟨x, w, hxlen, hwlen, hR, rfl⟩
    refine ⟨x ++ w, ?_, ?_⟩
    · rw [List.length_append, hxlen, hwlen]
      have := two_mul_le_succ_pow4 n; omega
    · intro a ha
      exact onesTable_eval R x w a (hwlen.trans hxlen.symm) (ha.trans hxlen.symm) hR

private def streamInit (u : List Bool) : List Bool :=
  false :: (List.replicate (2 * u.length) false ++ [true])

private def streamStep (p : List Bool × Bool) : List Bool :=
  if !(p.1.tail.headD true) then
    p.1.headD false :: (p.1.tail.tail ++ [p.2])
  else
    (p.1.headD false || !p.2) :: p.1.tail

private def streamOut (R : List Bool × List Bool → Bool) (q : List Bool) : Bool :=
  !q.headD true &&
    (let buf := q.tail.tail
     let n := buf.length / 2
     R (buf.take n, buf.drop n))

private lemma streamStep_foldl_le (n : ℕ) (v : List Bool) (hv : v.length ≤ 2 * n) :
    v.foldl (fun s b => streamStep (s, b)) (streamInit (List.replicate n false)) =
      false :: (List.replicate (2 * n - v.length) false ++ true :: v) := by
  induction v using List.reverseRecOn with
  | nil => simp [streamInit]
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton] at hv
    rw [List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    have hpos : 2 * n - xs.length = (2 * n - (xs.length + 1)) + 1 := by omega
    rw [hpos, List.replicate_succ, List.cons_append]
    unfold streamStep
    simp [List.append_assoc]

private lemma streamStep_foldl_ge (n : ℕ) (v : List Bool) (hv : 2 * n ≤ v.length) :
    v.foldl (fun s b => streamStep (s, b)) (streamInit (List.replicate n false)) =
      ((v.drop (2 * n)).any (fun b => !b)) :: (true :: v.take (2 * n)) := by
  have hsplit : v = v.take (2 * n) ++ v.drop (2 * n) := (List.take_append_drop (2 * n) v).symm
  conv_lhs => rw [hsplit]
  rw [List.foldl_append]
  have hpre := streamStep_foldl_le n (v.take (2 * n)) (by simp [List.length_take])
  have htk_len : (v.take (2 * n)).length = 2 * n := by simp [List.length_take, hv]
  rw [hpre, htk_len, Nat.sub_self, List.replicate_zero, List.nil_append]
  suffices htail : ∀ (suf : List Bool) (bad : Bool),
      suf.foldl (fun s b => streamStep (s, b)) (bad :: (true :: v.take (2 * n))) =
        (bad || suf.any (fun b => !b)) :: (true :: v.take (2 * n)) by
    simpa using htail (v.drop (2 * n)) false
  intro suf
  induction suf with
  | nil => intro bad; simp
  | cons b tl ih =>
    intro bad
    simp only [List.foldl_cons, List.any_cons]
    have hstep : streamStep ((bad :: (true :: v.take (2 * n))), b) =
        ((bad || !b) :: (true :: v.take (2 * n))) := rfl
    rw [hstep, ih (bad || !b), Bool.or_assoc]

/-- Equal-length NP relation with all-ones ground pair `(1^n, 1^n)` that is hard for `2^t`-padded machines. -/
def H1 : Prop :=
  ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    (∀ n, R (List.replicate n true, List.replicate n true) = true) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ R (x, w) = true)

/-- Polynomial-time compilation of the all-ones-default evaluator and `(2n+2)`-bit streaming reader. -/
def H2 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
    IsPolyTime (fun p : List Bool × List Bool =>
      let c := p.1
      let a := p.2
      let n := a.length
      let i := a.foldl (fun j b => 2 * j + cond b 1 0) 0
      if c.length = 2 * n ∧ R (c.take n, c.drop n) = true ∧ i < 2 * n then
        c.getD i false
      else true) ∧
    IsPolyTime (fun u : List Bool => false :: (List.replicate (2 * u.length) false ++ [true])) ∧
    IsPolyTime (fun p : List Bool × Bool =>
      if !(p.1.tail.headD true) then p.1.headD false :: (p.1.tail.tail ++ [p.2])
      else (p.1.headD false || !p.2) :: p.1.tail) ∧
    IsPolyTime (fun q : List Bool =>
      !q.headD true &&
        (let buf := q.tail.tail
         let n := buf.length / 2
         R (buf.take n, buf.drop n)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2.H2 := by
  rintro ⟨R, hR, hones, hhard⟩ hComp
  obtain ⟨hEval, hInit, hStep, hOut⟩ := hComp R hR
  refine ⟨onesEval R, hEval, ?_, ?_⟩
  · refine ⟨streamInit, streamStep, streamOut R, hInit, hStep, hOut, ?_⟩
    intro n v hv
    by_cases h2n : 2 * n ≤ v.length
    · have hq := streamStep_foldl_ge n v h2n
      rw [hq]
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, List.length_take]; omega
      · intro _
        constructor
        · intro hout
          unfold streamOut at hout
          simp only [List.headD_cons, List.tail_cons, Bool.and_eq_true, Bool.not_eq_true'] at hout
          obtain ⟨hno_false, hRbuf⟩ := hout
          have htk_len : (v.take (2 * n)).length = 2 * n := by simp [List.length_take, h2n]
          rw [htk_len, show 2 * n / 2 = n by omega] at hRbuf
          have hdrop_eq : (v.take (2 * n)).drop n = (v.drop n).take n := by
            rw [List.drop_take]; congr 1; omega
          have htake_eq : (v.take (2 * n)).take n = v.take n := by
            rw [List.take_take, min_eq_left (by omega)]
          rw [hdrop_eq, htake_eq] at hRbuf
          let x := v.take n
          let w := (v.drop n).take n
          have hxlen : x.length = n := by simp [x, List.length_take]; omega
          have hwlen : w.length = n := by simp [w, List.length_take, List.length_drop]; omega
          refine ⟨onesTable x w, by rw [onesTable_length x w (hwlen.trans hxlen.symm), hxlen], ?_,
            (table_char R hones n (onesTable x w)
              (by rw [onesTable_length x w (hwlen.trans hxlen.symm), hxlen])).mpr
              ⟨x, w, hxlen, hwlen, hRbuf, rfl⟩⟩
          apply List.ext_getElem
          · rw [List.length_take, onesTable_length x w (hwlen.trans hxlen.symm), hxlen, min_eq_left hv]
          · intro i hi1 hi2
            rw [List.getElem_take]
            unfold onesTable
            by_cases hi_n : i < n
            · rw [List.getElem_append_left (by rw [List.length_append, hxlen, hwlen]; omega),
                  List.getElem_append_left (by rw [hxlen]; exact hi_n)]
              simp [x, List.getElem_take]
            · by_cases hi_2n : i < 2 * n
              · rw [List.getElem_append_left (by rw [List.length_append, hxlen, hwlen]; omega),
                    List.getElem_append_right (by rw [hxlen]; omega)]
                simp [w, List.getElem_take, List.getElem_drop, hxlen]
                congr 1; omega
              · rw [List.getElem_append_right (by rw [List.length_append, hxlen, hwlen]; omega),
                    List.getElem_replicate]
                have hmem : v[i] ∈ v.drop (2 * n) := by
                  have hlt_d : i - 2 * n < (v.drop (2 * n)).length := by simp; omega
                  have hget : (v.drop (2 * n))[i - 2 * n] = v[i] := by
                    simp [List.getElem_drop, show 2 * n + (i - 2 * n) = i by omega]
                  rw [← hget]
                  exact List.getElem_mem hlt_d
                by_contra hne
                have hfalse : v[i] = false := by cases hv_i : v[i] <;> simp_all
                have hany : (v.drop (2 * n)).any (fun b => !b) = true :=
                  List.any_eq_true.mpr ⟨v[i], hmem, by rw [hfalse]; rfl⟩
                rw [hany] at hno_false
                exact Bool.false_ne_true.symm hno_false
        · rintro ⟨table, htlen, hpref, hcode⟩
          obtain ⟨x, w, hxlen, hwlen, hRxw, rfl⟩ := (table_char R hones n table htlen).mp hcode
          unfold streamOut
          simp only [List.headD_cons, List.tail_cons, Bool.and_eq_true, Bool.not_eq_true']
          have htk_len : (v.take (2 * n)).length = 2 * n := by simp [List.length_take, h2n]
          rw [htk_len, show 2 * n / 2 = n by omega]
          constructor
          · cases hany : (v.drop (2 * n)).any (fun b => !b) with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨b, hbmem, hbf⟩ := List.any_eq_true.mp hany
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbmem
              have hbf' : (v.drop (2 * n))[j] = false := by
                cases h : (v.drop (2 * n))[j] <;> simp_all
              have hvi : (onesTable x w)[2 * n + j]? = some false := by
                have h1 : (v.drop (2 * n))[j]? = some false := by
                  rw [List.getElem?_eq_getElem hj]; exact congrArg some hbf'
                rw [List.getElem?_drop] at h1
                have hlt : 2 * n + j < v.length := by simp at hj; omega
                rw [← hpref, List.getElem?_take_of_lt hlt] at h1
                exact h1
              unfold onesTable at hvi
              rw [List.getElem?_append_right (by rw [List.length_append, hxlen, hwlen]; omega)] at hvi
              have hsub : 2 * n + j - (x ++ w).length < 2 ^ x.length - 2 * x.length := by
                simp only [List.length_append, hxlen, hwlen] at *; simp at hj; omega
              rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hsub),
                  List.getElem_replicate] at hvi
              exact Bool.false_ne_true.symm (Option.some.inj hvi)
          · have hv2n : v.take (2 * n) = x ++ w := by
              rw [← hpref, List.take_take, min_eq_left h2n]
              unfold onesTable
              rw [List.take_left' (by rw [List.length_append, hxlen, hwlen]; omega)]
            rw [hv2n, List.take_left' hxlen, List.drop_left' hxlen]
            exact hRxw
    · have hq := streamStep_foldl_le n v (by omega)
      rw [hq]
      refine ⟨?_, fun h => absurd h h2n⟩
      simp only [List.length_cons, List.length_append, List.length_replicate]
      omega
  · rintro ⟨test, htest, hdec⟩
    apply hhard
    refine ⟨test, htest, ?_⟩
    intro t ht x hx
    rw [hdec t ht x hx]
    constructor
    · rintro ⟨table, htlen, hpref, hcode⟩
      obtain ⟨x', w, hx'len, hwlen, hRxw, rfl⟩ := (table_char R hones x.length table htlen).mp hcode
      have hxx : x' = x := by
        rw [← hpref]
        unfold onesTable
        rw [List.append_assoc, List.take_left' hx'len]
      subst hxx
      exact ⟨w, hwlen, hRxw⟩
    · rintro ⟨w, hwlen, hRxw⟩
      refine ⟨onesTable x w, by rw [onesTable_length x w hwlen], ?_,
        (table_char R hones x.length (onesTable x w) (onesTable_length x w hwlen)).mpr
          ⟨x, w, rfl, hwlen, hRxw, rfl⟩⟩
      unfold onesTable
      rw [List.append_assoc, List.take_left' rfl]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3
