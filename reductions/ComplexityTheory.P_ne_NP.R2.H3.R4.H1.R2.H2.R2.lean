import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2
-- One-way function image membership (`∃ w, |w| = |x| ∧ f w = x`) with compact `n`-bit
-- truth-table codes `c = w` and a `(2n+2)`-bit streaming reader.

/-!
# OWF range membership to short-code streaming gap

Given a length-preserving polynomial-time function `f` with `f (0^n) = 0^n` whose image
membership problem (`∃ w, |w| = |x| ∧ f w = x`) is hard for `2^t`-padded polynomial-time
deciders (`3 * |x| ≤ t^4`), define the `n`-bit code evaluator
`eval (c, a) = if |c| = |a| ∧ index a < 2 * |a| then (f c ++ c).getD (index a) false else false`.
Every representable `2^n`-bit truth table has the exact form `f w ++ w ++ 0^(2^n - 2n)`
for some `w ∈ {0,1}^n` (including invalid codes `|c| ≠ n`, which produce `0^(2^n)` via
`w = 0^n`). Hence `viable n x` at length `n` is exact OWF image membership `∃ w, f w = x`,
while a `(2n + 2)`-bit streaming machine buffers the first `2n` bits in `v` using a unary
countdown marker `false^(2n - k) ++ [true] ++ v`, then checks the zero suffix and
`f (v[n..2n)) = v[0..n)`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2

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
    · have heven : k % 2 = 0 := by omega
      simp [hodd]; omega

private lemma two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  cases n with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ k ih => rw [pow_succ _ (k + 1)]; omega

private lemma n_le_succ_pow4 (n : ℕ) : n ≤ (n + 1) ^ 4 := by
  have h1 : n + 1 ≤ (n + 1) ^ 4 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private def owfEval (f : List Bool → List Bool) (p : List Bool × List Bool) : Bool :=
  let c := p.1
  let a := p.2
  let n := a.length
  let i := a.foldl (fun j b => 2 * j + cond b 1 0) 0
  if c.length = n ∧ i < 2 * n then
    (f c ++ c).getD i false
  else false

private def owfTable (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  (f w ++ w) ++ List.replicate (2 ^ w.length - 2 * w.length) false

private lemma owfTable_length (f : List Bool → List Bool) (hlen : ∀ w, (f w).length = w.length)
    (w : List Bool) : (owfTable f w).length = 2 ^ w.length := by
  unfold owfTable
  have h2 := two_mul_le_two_pow w.length
  simp only [List.length_append, hlen, List.length_replicate]
  omega

private lemma owfTable_eval (f : List Bool → List Bool) (hlen : ∀ w, (f w).length = w.length)
    (w a : List Bool) (ha : a.length = w.length) :
    owfEval f (w, a) = ((owfTable f w)[addrIdx a]?).getD false := by
  unfold owfEval owfTable
  change (if w.length = a.length ∧ addrIdx a < 2 * a.length then
      (f w ++ w).getD (addrIdx a) false else false) =
    (((f w ++ w) ++ List.replicate (2 ^ w.length - 2 * w.length) false)[addrIdx a]?).getD false
  have hwa : w.length = a.length := ha.symm
  have hfw_len : (f w ++ w).length = 2 * a.length := by rw [List.length_append, hlen, ha]; omega
  by_cases hi : addrIdx a < 2 * a.length
  · rw [if_pos ⟨hwa, hi⟩, List.getElem?_append_left (by omega)]
    rw [List.getD_eq_getElem?_getD]
  · rw [if_neg (by intro h; exact hi h.2)]
    rw [List.getElem?_append_right (by omega)]
    have hlt : addrIdx a < 2 ^ a.length := addrIdx_lt a
    rw [ha] at hlt
    have hsub : addrIdx a - (f w ++ w).length < 2 ^ w.length - 2 * w.length := by omega
    rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hsub)]
    simp

private lemma table_char (f : List Bool → List Bool)
    (hlen : ∀ w, (f w).length = w.length)
    (hzero : ∀ n, f (List.replicate n false) = List.replicate n false)
    (n : ℕ) (table : List Bool) (htlen : table.length = 2 ^ n) :
    (∃ c : List Bool, c.length ≤ (n + 1) ^ 4 ∧ ∀ a : List Bool, a.length = n →
        owfEval f (c, a) = (table[addrIdx a]?).getD false) ↔
      ∃ w : List Bool, w.length = n ∧ table = owfTable f w := by
  constructor
  · rintro ⟨c, _, hc⟩
    by_cases hcn : c.length = n
    · refine ⟨c, hcn, ?_⟩
      apply List.ext_getElem
      · rw [htlen, owfTable_length f hlen, hcn]
      · intro i hi1 _
        have hi2 : i < 2 ^ n := by omega
        have heq := hc (ofNatBE n i) (ofNatBE_length n i)
        rw [addrIdx_ofNatBE n i hi2] at heq
        have hev := owfTable_eval f hlen c (ofNatBE n i) (by rw [ofNatBE_length, hcn])
        rw [addrIdx_ofNatBE n i hi2] at hev
        have hget : (table[i]?).getD false = ((owfTable f c)[i]?).getD false := heq.symm.trans hev
        rw [List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem (by rw [owfTable_length f hlen, hcn]; exact hi2)] at hget
        exact hget
    · refine ⟨List.replicate n false, List.length_replicate, ?_⟩
      apply List.ext_getElem
      · rw [htlen, owfTable_length f hlen, List.length_replicate]
      · intro i hi1 _
        have hi2 : i < 2 ^ n := by omega
        have heq := hc (ofNatBE n i) (ofNatBE_length n i)
        rw [addrIdx_ofNatBE n i hi2] at heq
        have hfalse : owfEval f (c, ofNatBE n i) = false := by
          unfold owfEval
          dsimp only
          rw [ofNatBE_length]
          exact if_neg (fun h => hcn h.1)
        rw [hfalse] at heq
        rw [List.getElem?_eq_getElem hi1] at heq
        have ht_i : table[i] = false := heq.symm
        have hrep : owfTable f (List.replicate n false) = List.replicate (2 ^ n) false := by
          unfold owfTable
          rw [hzero n, List.length_replicate]
          have h2 := two_mul_le_two_pow n
          rw [← List.replicate_add, ← List.replicate_add]
          congr 1; omega
        simp [ht_i, hrep]
  · rintro ⟨w, hwn, rfl⟩
    refine ⟨w, by rw [hwn]; exact n_le_succ_pow4 n, ?_⟩
    intro a ha
    exact owfTable_eval f hlen w a (ha.trans hwn.symm)

private def streamInit (u : List Bool) : List Bool :=
  false :: (List.replicate (2 * u.length) false ++ [true])

private def streamStep (p : List Bool × Bool) : List Bool :=
  if !(p.1.tail.headD true) then
    p.1.headD false :: (p.1.tail.tail ++ [p.2])
  else
    (p.1.headD false || p.2) :: p.1.tail

private def streamOut (f : List Bool → List Bool) (q : List Bool) : Bool :=
  !q.headD true &&
    (let buf := q.tail.tail
     let n := buf.length / 2
     decide (f (buf.drop n) = buf.take n))

private lemma streamStep_foldl_le (n : ℕ) (v : List Bool) (hv : v.length ≤ 2 * n) :
    v.foldl (fun s b => streamStep (s, b)) (streamInit (List.replicate n false)) =
      false :: (List.replicate (2 * n - v.length) false ++ true :: v) := by
  induction v using List.reverseRecOn with
  | nil =>
    simp [streamInit]
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton] at hv
    rw [List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    have hpos : 2 * n - xs.length = (2 * n - (xs.length + 1)) + 1 := by omega
    rw [hpos, List.replicate_succ, List.cons_append]
    unfold streamStep
    simp [List.append_assoc]

private lemma streamStep_foldl_ge (n : ℕ) (v : List Bool) (hv : 2 * n ≤ v.length) :
    v.foldl (fun s b => streamStep (s, b)) (streamInit (List.replicate n false)) =
      ((v.drop (2 * n)).any id) :: (true :: v.take (2 * n)) := by
  have hsplit : v = v.take (2 * n) ++ v.drop (2 * n) := (List.take_append_drop (2 * n) v).symm
  conv_lhs => rw [hsplit]
  rw [List.foldl_append]
  have hpre := streamStep_foldl_le n (v.take (2 * n)) (by simp [List.length_take])
  have htk_len : (v.take (2 * n)).length = 2 * n := by simp [List.length_take, hv]
  rw [hpre, htk_len, Nat.sub_self, List.replicate_zero, List.nil_append]
  suffices htail : ∀ (suf : List Bool) (bad : Bool),
      suf.foldl (fun s b => streamStep (s, b)) (bad :: (true :: v.take (2 * n))) =
        (bad || suf.any id) :: (true :: v.take (2 * n)) by
    simpa using htail (v.drop (2 * n)) false
  intro suf
  induction suf with
  | nil => intro bad; simp
  | cons b tl ih =>
    intro bad
    simp only [List.foldl_cons, List.any_cons, id_eq]
    have hstep : streamStep ((bad :: (true :: v.take (2 * n))), b) =
        ((bad || b) :: (true :: v.take (2 * n))) := rfl
    rw [hstep, ih (bad || b), Bool.or_assoc]

/-- Length-preserving OWF with `f (0^n) = 0^n` whose image membership is hard for `2^t`-padded machines. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ w, (f w).length = w.length) ∧
    (∀ n, f (List.replicate n false) = List.replicate n false) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ f w = x)

/-- Polynomial-time compilation of the `n`-bit OWF evaluator and `(2n+2)`-bit streaming reader. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun p : List Bool × List Bool =>
      let c := p.1
      let a := p.2
      let n := a.length
      let i := a.foldl (fun j b => 2 * j + cond b 1 0) 0
      if c.length = n ∧ i < 2 * n then (f c ++ c).getD i false else false) ∧
    IsPolyTime (fun u : List Bool => false :: (List.replicate (2 * u.length) false ++ [true])) ∧
    IsPolyTime (fun p : List Bool × Bool =>
      if !(p.1.tail.headD true) then p.1.headD false :: (p.1.tail.tail ++ [p.2])
      else (p.1.headD false || p.2) :: p.1.tail) ∧
    IsPolyTime (fun q : List Bool =>
      !q.headD true &&
        (let buf := q.tail.tail
         let n := buf.length / 2
         decide (f (buf.drop n) = buf.take n)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2.H2 := by
  rintro ⟨f, hf, hlen, hzero, hhard⟩ hComp
  obtain ⟨hEval, hInit, hStep, hOut⟩ := hComp f hf
  refine ⟨owfEval f, hEval, ?_, ?_⟩
  · refine ⟨streamInit, streamStep, streamOut f, hInit, hStep, hOut, ?_⟩
    intro n v hv
    by_cases h2n : 2 * n ≤ v.length
    · have hq := streamStep_foldl_ge n v h2n
      rw [hq]
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, List.length_take]
        omega
      · intro _
        constructor
        · intro hout
          have hq_out : streamOut f (((v.drop (2 * n)).any id) :: (true :: v.take (2 * n))) =
              (!((v.drop (2 * n)).any id) &&
                decide (f ((v.take (2 * n)).drop ((v.take (2 * n)).length / 2)) =
                  (v.take (2 * n)).take ((v.take (2 * n)).length / 2))) := rfl
          rw [hq_out, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hout
          obtain ⟨hno_true, hfeq⟩ := hout
          have htk_len : (v.take (2 * n)).length = 2 * n := by simp [List.length_take, h2n]
          rw [htk_len, show 2 * n / 2 = n by omega] at hfeq
          have hdrop_eq : (v.take (2 * n)).drop n = (v.drop n).take n := by
            rw [List.drop_take]; congr 1; omega
          have htake_eq : (v.take (2 * n)).take n = v.take n := by
            rw [List.take_take, min_eq_left (by omega)]
          rw [hdrop_eq, htake_eq] at hfeq
          let w := (v.drop n).take n
          have hwlen : w.length = n := by simp [w, List.length_take, List.length_drop]; omega
          refine ⟨owfTable f w, by rw [owfTable_length f hlen, hwlen], ?_,
            (table_char f hlen hzero n (owfTable f w) (by rw [owfTable_length f hlen, hwlen])).mpr
              ⟨w, hwlen, rfl⟩⟩
          apply List.ext_getElem
          · rw [List.length_take, owfTable_length f hlen, hwlen, min_eq_left hv]
          · intro i hi1 hi2
            rw [List.getElem_take]
            unfold owfTable
            by_cases hi_n : i < n
            · rw [List.getElem_append_left (by rw [List.length_append, hlen, hwlen]; omega),
                  List.getElem_append_left (by rw [hlen, hwlen]; exact hi_n)]
              have := congrArg (fun l => l[i]?) hfeq
              rw [List.getElem?_eq_getElem (by rw [hlen, hwlen]; exact hi_n),
                  List.getElem?_eq_getElem (by rw [List.length_take]; omega),
                  List.getElem_take] at this
              exact Option.some.inj this
            · by_cases hi_2n : i < 2 * n
              · rw [List.getElem_append_left (by rw [List.length_append, hlen, hwlen]; omega),
                    List.getElem_append_right (by rw [hlen, hwlen]; omega)]
                simp [w, List.getElem_take, List.getElem_drop, hlen, hwlen]
                congr 1; omega
              · rw [List.getElem_append_right (by rw [List.length_append, hlen, hwlen]; omega),
                    List.getElem_replicate]
                have hmem : v[i] ∈ v.drop (2 * n) := by
                  have hlt_d : i - 2 * n < (v.drop (2 * n)).length := by simp; omega
                  have hget : (v.drop (2 * n))[i - 2 * n] = v[i] := by
                    simp [List.getElem_drop, show 2 * n + (i - 2 * n) = i by omega]
                  rw [← hget]
                  exact List.getElem_mem hlt_d
                by_contra hne
                have htrue : v[i] = true := by cases hv_i : v[i] <;> simp_all
                have hany : (v.drop (2 * n)).any id = true :=
                  List.any_eq_true.mpr ⟨v[i], hmem, htrue⟩
                rw [hany] at hno_true
                exact Bool.false_ne_true.symm hno_true
        · rintro ⟨table, htlen, hpref, hcode⟩
          obtain ⟨w, hwlen, rfl⟩ := (table_char f hlen hzero n table htlen).mp hcode
          have hq_out : streamOut f (((v.drop (2 * n)).any id) :: (true :: v.take (2 * n))) =
              (!((v.drop (2 * n)).any id) &&
                decide (f ((v.take (2 * n)).drop ((v.take (2 * n)).length / 2)) =
                  (v.take (2 * n)).take ((v.take (2 * n)).length / 2))) := rfl
          rw [hq_out, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          have htk_len : (v.take (2 * n)).length = 2 * n := by simp [List.length_take, h2n]
          rw [htk_len, show 2 * n / 2 = n by omega]
          constructor
          · cases hany : (v.drop (2 * n)).any id with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨b, hbmem, hbt⟩ := List.any_eq_true.mp hany
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbmem
              have hvi : (owfTable f w)[2 * n + j]? = some true := by
                have h1 : (v.drop (2 * n))[j]? = some true := by
                  rw [List.getElem?_eq_getElem hj]; exact congrArg some hbt
                rw [List.getElem?_drop] at h1
                have hlt : 2 * n + j < v.length := by simp at hj; omega
                rw [← hpref, List.getElem?_take_of_lt hlt] at h1
                exact h1
              unfold owfTable at hvi
              rw [List.getElem?_append_right (by rw [List.length_append, hlen, hwlen]; omega)] at hvi
              have hsub : 2 * n + j - (f w ++ w).length < 2 ^ w.length - 2 * w.length := by
                simp only [List.length_append, hlen, hwlen] at *; simp at hj; omega
              rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hsub),
                  List.getElem_replicate] at hvi
              exact Bool.false_ne_true (Option.some.inj hvi)
          · have hv2n : v.take (2 * n) = f w ++ w := by
              rw [← hpref, List.take_take, min_eq_left h2n]
              unfold owfTable
              rw [List.take_left' (by rw [List.length_append, hlen, hwlen]; omega)]
            rw [hv2n, List.drop_left' (by rw [hlen, hwlen]), List.take_left' (by rw [hlen, hwlen])]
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
      obtain ⟨w, hwlen, rfl⟩ := (table_char f hlen hzero x.length table htlen).mp hcode
      refine ⟨w, hwlen, ?_⟩
      rw [← hpref]
      unfold owfTable
      rw [List.append_assoc, List.take_left' (by rw [hlen, hwlen])]
    · rintro ⟨w, hwlen, hfw⟩
      refine ⟨owfTable f w, by rw [owfTable_length f hlen, hwlen], ?_,
        (table_char f hlen hzero x.length (owfTable f w) (by rw [owfTable_length f hlen, hwlen])).mpr
          ⟨w, hwlen, rfl⟩⟩
      unfold owfTable
      rw [List.append_assoc, List.take_left' (by rw [hlen, hwlen]), hfw]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2
