import OMAReductions.R_g_learn_two_halfspaces_distribution_free_R1

-- Reduction g-learn-two-halfspaces-distribution-free.R1.H1.R1 of step g-learn-two-halfspaces-distribution-free.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_g_learn_two_halfspaces_distribution_free_R1_H1_R1

open OMA.S_g_learn_two_halfspaces_distribution_free
open Finset

/-
Use one-sided boosting. Keep the active negatives uniform throughout.
Raise each positive weight by a factor of 1 + 1/s on a rejection.
A useful bit has a higher mean on the negatives. It may reject positives.

H1 is a two-sample question. The positive sample consists of c i copies
of each positive row. The second sample contains one copy per active
negative index. Only the absolute difference of the empirical means
matters. A useful bit can have either polarity, and success probability
1/s is enough. Only samples with small point masses and nearly matching
coordinate moments through degree three require a new bit.

H2 is an implementation question for arbitrary U and V. Split off the
trial tapes, scan the observed singletons, triples and trial bits, and
take either polarity to maximize the difference on the current weights.
Store the chosen tests and the maximum positive vote count. At query
time accept ties. With n at most s, at most 3*s+5 bits per test suffice
for the tag, polarity and either three unary indices, a point or a code.
There are s^4 tests and r is at least s^6. Multiplying all weights by
s^(s^4) gives integers for the comparisons and the rounded frequencies.
No quality of any trial or accuracy of the final vote is assumed in H2.

The proof handles the interval counts, rounding, simultaneous success
over all adaptive count vectors, and the gap above the positive maximum
that forces enough strict rejections.
-/

def H1 : Prop :=
  ∃ (U V : Word → Word) (A b K d : ℕ), FP U ∧ FP V ∧
    ∀ (n B r s : ℕ), 1 ≤ n → 200 ≤ s → n ≤ s → polyBound K d (n+B) ≤ s →
    s^6 ≤ r → r < (s+1)^6 →
    ∀ (f : Cube n → Bool) (xs : Fin (r^9) → Cube n) (mask : Cube (r^9)),
      let P := univ.filter (fun i => f (xs i) = true)
      let N := univ.filter (fun i => f (xs i) = false ∧ mask i = true)
      P.Nonempty → r^6 ≤ N.card →
      (∃ w v : (Fin n → ℤ) × ℤ,
        let S := fun (p : (Fin n → ℤ) × ℤ) i =>
          2 * ((∑ j, if xs i j then p.1 j else 0) - p.2) + 1
        (vector encInt w.1 ++ vector encInt v.1 ++ encInt w.2 ++ encInt v.2).length ≤ B ∧
        (∀ i, f (xs i) = true ↔ 0 < S w i ∧ 0 < S v i) ∧
        (∀ a b : Bool, ¬ (a ∧ b) →
          r^3 ≤ (N.filter fun i => decide (0 < S w i) = a ∧ decide (0 < S v i) = b).card) ∧
        ∀ l h : Fin (r^9),
          let I := N.filter (fun i => l ≤ i ∧ i ≤ h)
          let Q := fun (L : List (((Fin n → ℤ) × ℤ) × ((Fin n → ℤ) × ℤ))) i =>
            (L.map fun q => S q.1 i * S q.2 i).sum
          r^3 ≤ I.card → ¬ ∃ L, (∀ i ∈ P, 0 < Q L i) ∧ (∀ i ∈ I, Q L i < 0)) →
      ∀ c : Fin (r^9) → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ r^10 + 1) →
      r^10 ≤ (∑ i ∈ P, c i) → (∑ i ∈ P, c i) ≤ r^10 + P.card →
      let w := fun i => (c i : ℝ)
      let D := fun h : Cube n → Bool =>
        (∑ i ∈ N, if h (xs i) then (1 : ℝ) else 0) / N.card -
        (∑ i ∈ P, if h (xs i) then w i else 0) / (∑ i ∈ P, w i)
      (∀ x, |D (fun z => decide (z = x))| < 4 / s) →
      (∀ j k l, |D (fun z => z j && z k && z l)| < 4 / s) →
      1 / (s : ℝ) ≤ avg (polyBound A b r) (fun y =>
        let v := U (tuple [trainingInput (tuple [unary n, unary B]) f xs,
          List.ofFn mask, vector encNat c, List.ofFn y])
        let u : Cube s := fun j => v[j.val]?.getD false
        indicator (4 / s ≤ |D (fun x => (V (tuple [List.ofFn u, List.ofFn x])).head?.getD false)|))

def H2 : Prop :=
  ∀ (U V : Word → Word) (A b : ℕ), FP U → FP V →
  ∃ (F G : Word → Word) (C d : ℕ), FP F ∧ FP G ∧
    ∀ (n B r : ℕ), 1 ≤ n → n^6 ≤ r → 200^6 ≤ r →
    ∃ s e : ℕ, s^6 ≤ r ∧ r < (s+1)^6 ∧
    ∃ E : Cube (polyBound C d r) ≃ (Fin (r * (r^10 + 2)) → Cube (polyBound A b r)) × Cube e,
    ∀ (f : Cube n → Bool) (xs : Fin (r^9) → Cube n) (mask : Cube (r^9))
      (coins : Cube (polyBound C d r)),
      let P := univ.filter (fun i => f (xs i) = true)
      let N := univ.filter (fun i => f (xs i) = false ∧ mask i = true)
      P.Nonempty → N.Nonempty →
      let z := F (tuple [trainingInput (tuple [unary n, unary B]) f xs,
        List.ofFn mask, List.ofFn coins])
      let a : Cube r := fun j => z[j.val]?.getD false
      ∃ H : ℕ → Cube n → Bool,
      let L := fun t x => ((range t).filter (fun j => H j x = true)).card
      (∀ x : Cube n, (G (tuple [List.ofFn a, List.ofFn x])).head?.getD false = true ↔
        ∃ i ∈ P, L (s^4) x ≤ L (s^4) (xs i)) ∧
      ∀ t < s^4,
      let c := fun i => L t (xs i)
      let w := fun i => (1 + 1 / (s : ℝ)) ^ c i
      let D := fun h : Cube n → Bool =>
        (∑ i ∈ N, if h (xs i) then (1 : ℝ) else 0) / N.card -
        (∑ i ∈ P, if h (xs i) then w i else 0) / (∑ i ∈ P, w i)
      let m := fun i => if i ∈ P then ⌊w i * r^10 / (∑ j ∈ P, w j)⌋₊ + 1 else 1
      D (H t) < 3 / s →
      (∀ x, |D (fun z => decide (z = x))| < 3 / s) ∧
      (∀ j k l, |D (fun z => z j && z k && z l)| < 3 / s) ∧
      ∀ j, let y := (E coins).1 j
           let v := U (tuple [trainingInput (tuple [unary n, unary B]) f xs,
          List.ofFn mask, vector encNat m, List.ofFn y])
           let u : Cube s := fun i => v[i.val]?.getD false
           |D (fun x => (V (tuple [List.ofFn u, List.ofFn x])).head?.getD false)| < 3 / s

open OMA.R_g_learn_two_halfspaces_distribution_free_R1
-- Use ranks in the active set, so arbitrary gaps in the mask do not matter.
lemma block_pack {m k : ℕ} (N : Finset (Fin m)) (hk : 0 < k)
    (hs : k * k ≤ N.card) :
    ∃ l u : Fin k → Fin m,
      (∀ j, (N.filter (fun i => l j ≤ i ∧ i ≤ u j)).card = k) ∧
      ∀ j t, j < t → u j < l t := by
  let e := N.orderEmbOfFin rfl
  have hbound (j : Fin k) : j.val * k + k ≤ N.card := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right k j.isLt).trans hs
  let pos : Fin k → Fin k → Fin N.card := fun j t =>
    ⟨j.val * k + t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) (hbound j)⟩
  let a : Fin k := ⟨0,hk⟩
  let b : Fin k := ⟨k-1,by omega⟩
  refine ⟨fun j => e (pos j a), fun j => e (pos j b), ?_, ?_⟩
  · intro j
    have eq : N.filter (fun i => e (pos j a) ≤ i ∧ i ≤ e (pos j b)) =
        univ.image (fun t => e (pos j t)) := by
      ext i
      constructor
      · intro h
        obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp h
        obtain ⟨z,hz⟩ := (N.orderIsoOfFin rfl).surjective ⟨i,hi⟩
        have he : e z = i := congrArg Subtype.val hz
        rw [← he, e.le_iff_le] at h₁ h₂
        change j.val * k + 0 ≤ z.val at h₁
        change z.val ≤ j.val * k + (k-1) at h₂
        refine mem_image.mpr ⟨⟨z.val-j.val*k,by omega⟩,mem_univ _,?_⟩
        rw [← he]
        apply congrArg e
        apply Fin.ext
        change j.val * k + (z.val - j.val * k) = z.val
        omega
      · intro h
        obtain ⟨t,_,rfl⟩ := mem_image.mp h
        refine mem_filter.mpr ⟨N.orderEmbOfFin_mem _ _,e.monotone ?_,e.monotone ?_⟩
        · change j.val * k + 0 ≤ j.val * k + t.val
          omega
        · change j.val * k + t.val ≤ j.val * k + (k-1)
          omega
    rw [eq, card_image_of_injective, card_univ, Fintype.card_fin]
    intro x y h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.injective h)))
  · intro j t hj
    apply e.strictMono
    change j.val * k + (k-1) < t.val * k + 0
    have h := Nat.mul_le_mul_right k (show j.val + 1 ≤ t.val from hj)
    rw [Nat.succ_mul] at h
    omega

lemma many_occurrences {m k : ℕ} (N : Finset (Fin m)) (hk : 0 < k)
    (hs : k * k ≤ N.card) (p : Fin m → Prop) [DecidablePred p]
    (hit : ∀ l u : Fin m, let I := N.filter (fun i => l ≤ i ∧ i ≤ u)
      k ≤ I.card → ∃ i ∈ I, p i) :
    k ≤ (N.filter p).card := by
  obtain ⟨l,u,hsize,hsep⟩ := block_pack N hk hs
  have aux (j) : ∃ i ∈ N, l j ≤ i ∧ i ≤ u j ∧ p i := by
    obtain ⟨i,hi,hi'⟩ := hit (l j) (u j) (hsize j).ge
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨i,h₀,h₁,h₂,hi'⟩
  choose f hf hl hu hg using aux
  have hinj : StrictMono f := by
    intro a b hab
    exact lt_of_le_of_lt (hu a) ((hsep a b hab).trans_le (hl b))
  have hv : univ.image f ⊆ N.filter p := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨hf j, hg j⟩
  simpa only [card_image_of_injective _ hinj.injective,card_univ,Fintype.card_fin]
    using card_le_card hv

lemma size_init {n B r K d : ℕ}
    (h : polyBound ((K+200)^6) ((d+1)*6) (n+B) ≤ r) :
    n^6 ≤ r ∧ 200^6 ≤ r ∧ (polyBound K d (n+B))^6 ≤ r := by
  have hr : (polyBound (K+200) (d+1) (n+B))^6 ≤ r := by
    simpa only [polyBound, mul_pow, pow_mul] using h
  have h1 : n+B+1 ≤ polyBound (K+200) (d+1) (n+B) := by
    unfold polyBound
    rw [pow_succ, ← mul_assoc]
    have ht : 1 ≤ (K+200)*(n+B+1)^d := Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa using Nat.mul_le_mul_right (n+B+1) ht
  have h2 : 200 ≤ polyBound (K+200) (d+1) (n+B) := by
    have ht : 1 ≤ (n+B+1)^(d+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa [polyBound] using Nat.mul_le_mul (show 200 ≤ K+200 by omega) ht
  have h3 : polyBound K d (n+B) ≤ polyBound (K+200) (d+1) (n+B) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  exact ⟨(Nat.pow_le_pow_left (le_trans (by omega : n ≤ n+B+1) h1) 6).trans hr,
    (Nat.pow_le_pow_left h2 6).trans hr, (Nat.pow_le_pow_left h3 6).trans hr⟩

lemma from_sixth {v r s : ℕ} (h : v^6 ≤ r) (hr : r < (s+1)^6) : v ≤ s := by
  by_contra! h'
  exact (not_le_of_gt hr) ((Nat.pow_le_pow_left h' 6).trans h)

lemma tally_succ {m : ℕ} (h : ℕ → Fin m → Bool) (t : ℕ) (i : Fin m) :
    ((range (t+1)).filter fun j => h j i = true).card =
    ((range t).filter fun j => h j i = true).card + if h t i then 1 else 0 := by
  rw [range_add_one, filter_insert]
  have hh : t ∉ (range t).filter (fun j => h j i = true) := by simp
  cases h t i <;> simp [hh]

-- Rounded multiplicities preserve all Boolean means at once.
lemma ratio_stability {m a b x u e : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (hab : a ≤ m) (hub : a ≤ u) (hu : u ≤ a + x)
    (hb : m ≤ b) (hb' : b ≤ m + x) (hx : x ≤ e*m) :
    |u / b - a / m| ≤ e := by
  have h0 : 0 < b := hm.trans_le hb
  have hx' : 0 ≤ e := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ e*m) hm
  have hv : a / m ≤ 1 := (div_le_iff₀ hm).mpr (by simpa)
  have hw : 0 ≤ a / m := div_nonneg ha hm.le
  have he := mul_le_mul_of_nonneg_left hb hx'
  have h₁ := mul_le_mul_of_nonneg_left hb hw
  have h₂ := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hb)
  have h₃ := div_mul_cancel₀ a hm.ne'
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ h0]
    linarith only [hu,hx,he,h₁,h₃]
  · rw [sub_le_comm, le_div_iff₀ h0]
    linarith only [hub,hx,he,hb',h₂,h₃]

lemma round_sample {r s : ℕ} (hs : 0 < s) (hr : s ≤ r) (P : Finset (Fin (r^9)))
    (hp : P.Nonempty) (w : Fin (r^9) → ℝ) (hw : ∀ i, 0 < w i) :
    let a := fun i => if i ∈ P then ⌊w i * r^10 / (∑ j ∈ P, w j)⌋₊ + 1 else 1
    (∀ i, 1 ≤ a i ∧ a i ≤ r^10 + 1) ∧
    (r^10 ≤ ∑ i ∈ P, a i) ∧ (∑ i ∈ P, a i) ≤ r^10 + P.card ∧
    ∀ g : Fin (r^9) → Bool,
      |(∑ i ∈ P, if g i then (a i : ℝ) else 0) / (∑ i ∈ P, (a i:ℝ)) -
       (∑ i ∈ P, if g i then w i else 0) / (∑ i ∈ P, w i)| ≤ 1 / (s:ℝ) := by
  intro a
  have hrr : 0 < r := hs.trans_le hr
  have M : (0:ℝ) < r^10 := by positivity
  let Z := ∑ j ∈ P, w j
  have hz : 0 < Z := sum_pos (fun i _ => hw i) hp
  let y := fun i => w i * (r:ℝ)^10 / Z
  have yp (i) : 0 ≤ y i := div_nonneg (mul_nonneg (hw i).le M.le) hz.le
  have hy (i) (hi : i ∈ P) : y i ≤ a i ∧ (a i:ℝ) ≤ y i + 1 := by
    have eq : a i = ⌊y i⌋₊ + 1 := if_pos hi
    rw [eq, Nat.cast_add, Nat.cast_one]
    exact ⟨(Nat.lt_floor_add_one _).le,add_le_add_left (Nat.floor_le (yp i)) _⟩
  have sy : ∑ i ∈ P, y i = (r:ℝ)^10 := by
    unfold y
    rw [← sum_div, ← sum_mul]
    change Z * (r:ℝ)^10 / Z = _
    field_simp
  have low : (r:ℝ)^10 ≤ ∑ i ∈ P, (a i : ℝ) := sy ▸
    sum_le_sum (s := P) (fun i hi => (hy i hi).1)
  have high : (∑ i ∈ P, (a i : ℝ)) ≤ (r:ℝ)^10 + P.card := by
    refine (sum_le_sum (s := P) (fun i hi => (hy i hi).2)).trans ?_
    rw [sum_add_distrib,sy]
    simp
  refine ⟨?_,by exact_mod_cast low,by exact_mod_cast high,?_⟩
  · intro i
    by_cases hi : i ∈ P
    · have h := single_le_sum (s := P) (f := y) (fun j _ => yp j) hi
      rw [sy] at h
      refine ⟨by simp [a,hi],?_⟩
      exact_mod_cast ((hy i hi).2.trans (add_le_add_left h 1))
    · simp [a,hi]
  intro g
  let Y := ∑ i ∈ P, if g i then y i else 0
  have hY : Y / (r:ℝ)^10 = (∑ i ∈ P, if g i then w i else 0) / Z := by
    unfold Y y
    rw [← sum_filter, ← sum_filter, ← sum_div, ← sum_mul]
    field_simp
  rw [← hY]
  apply ratio_stability (x := P.card) M _ _ _ _ low high
  · have hcard : P.card ≤ r^9 := (card_le_univ P).trans (by simp)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0:ℝ) < s)]
    exact_mod_cast (show P.card * s ≤ r^10 by
      rw [pow_succ r 9]
      exact Nat.mul_le_mul hcard hr)
  · exact sum_nonneg fun i _ => by split; exact yp i; exact le_rfl
  · rw [← sy]
    exact sum_le_sum fun i _ => by split; exact le_rfl; exact yp i
  · exact sum_le_sum fun i hi => by split; exact (hy i hi).1; exact le_rfl
  · calc
      _ ≤ ∑ i ∈ P, ((if g i then y i else 0) + 1) := by
        apply sum_le_sum
        intro i hi
        split
        · exact (hy i hi).2
        · norm_num
      _ = _ := by simp [sum_add_distrib,Y]

lemma edge_transfer {a u v s : ℝ} (h : |u - v| ≤ 1 / s) :
    |a - u| ≤ |a - v| + 1 / s := by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h, le_abs_self (a-v), neg_le_abs (a-v)]

lemma ind_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  by_cases hp : P
  · rw [ind_true hp, ind_true (h hp)]
  · simp only [indicator, if_neg hp]
    split <;> norm_num

lemma avg_step {q : ℕ} {P Q : Cube q → Prop} {a : ℝ}
    (hp : a ≤ avg q (fun y => indicator (P y))) (h : ∀ y, P y → Q y) :
    a ≤ avg q (fun y => indicator (Q y)) := by
  apply hp.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun y _ => ind_mono (h y)

lemma transfer_cubic_gap {s u v a : ℝ} (he : |u-v| ≤ 1 / s)
    (h : |a-v| < 3 / s) : |a-u| < 4 / s := by
  calc
    |a-u| ≤ |a-v| + 1 / s := edge_transfer he
    _ < 3 / s + 1 / s := add_lt_add_left h _
    _ = 4 / s := by ring

lemma rounded_bits {n r s q : ℕ} (hs : 0 < s) (hr : s ≤ r)
    (P N : Finset (Fin (r^9))) (hp : P.Nonempty) (xs : Fin (r^9) → Cube n)
    (T : (Fin (r^9) → ℕ) → Cube q → Cube n → Bool)
    (weak : ∀ m : Fin (r^9) → ℕ, (∀ i, 1 ≤ m i ∧ m i ≤ r^10+1) →
      r^10 ≤ (∑ i ∈ P, m i) → (∑ i ∈ P, m i) ≤ r^10 + P.card →
      let D := fun h : Cube n → Bool =>
        (∑ i ∈ N, if h (xs i) then (1:ℝ) else 0) / N.card -
        (∑ i ∈ P, if h (xs i) then (m i:ℝ) else 0) / (∑ i ∈ P, (m i:ℝ))
      (∀ x, |D (fun z => decide (z = x))| < 4 / s) →
      (∀ j k l, |D (fun z => z j && z k && z l)| < 4 / s) →
      1 / (s:ℝ) ≤ avg q (fun y => indicator (4 / s ≤ |D (T m y)|))) :
    ∀ c : Fin (r^9) → ℕ,
      let w := fun i => (1 + 1 / (s:ℝ))^c i
      let m := fun i => if i ∈ P then ⌊w i * r^10 / (∑ j ∈ P, w j)⌋₊ + 1 else 1
      let D := fun h : Cube n → Bool =>
        (∑ i ∈ N, if h (xs i) then (1:ℝ) else 0) / N.card -
        (∑ i ∈ P, if h (xs i) then w i else 0) / (∑ i ∈ P, w i)
      (∀ x, |D (fun z => decide (z = x))| < 3 / s) →
      (∀ j k l, |D (fun z => z j && z k && z l)| < 3 / s) →
      1 / (s:ℝ) ≤ avg q (fun y => indicator (3 / s ≤ |D (T m y)|)) := by
  intro c w m D h₀ h₁
  have hw (i) : 0 < w i := by unfold w; positivity
  obtain ⟨hb₀,hb₁,hb₂,herr⟩ := round_sample hs hr P hp w hw
  let D' := fun h : Cube n → Bool =>
    (∑ i ∈ N, if h (xs i) then (1:ℝ) else 0) / N.card -
    (∑ i ∈ P, if h (xs i) then (m i:ℝ) else 0) / (∑ i ∈ P, (m i:ℝ))
  have tiny (h : Cube n → Bool) (h' : |D h| < 3 / s) : |D' h| < 4 / s := by
    exact transfer_cubic_gap (s := (s:ℝ)) (a := (∑ i ∈ N, if h (xs i) then (1:ℝ) else 0) / N.card)
      (herr (fun i => h (xs i))) h'
  have prob := weak m hb₀ hb₁ hb₂ (fun x => tiny (fun z => decide (z = x)) (h₀ x))
    (fun j k l => tiny (fun z => z j && z k && z l) (h₁ j k l))
  refine avg_step (P := fun y => 4 / (s:ℝ) ≤ |D' (T m y)|)
    (Q := fun y => 3 / (s:ℝ) ≤ |D (T m y)|) prob ?_
  intro y high
  exact le_of_not_gt (fun low => (not_lt_of_ge high) (tiny (T m y) low))

-- The positive weights grow only on rejected examples.
lemma log_price {s : ℝ} (hs : 0 < s) :
    1 - 1 / s ≤ s * Real.log (1 + 1 / s) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / s)⁻¹ by positivity)
  rw [Real.log_inv] at h
  calc
    _ ≤ s * (1 - (1 + 1 / s)⁻¹) := by
      field_simp
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hs.le

set_option maxHeartbeats 600000 in
lemma log_budget {s r p : ℕ} (hs : 200 ≤ s) (hr : r < (s+1)^6)
    (hp : 0 < p) (hpr : p ≤ r^9) :
    (s : ℝ) * Real.log p ≤ (s : ℝ)^4 / s := by
  have hh : (200 : ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0 : ℝ) < s := by linarith
  have h : p ≤ (s+1)^54 := by
    have hh := hpr.trans (Nat.pow_le_pow_left hr.le 9)
    rw [← pow_mul] at hh
    exact hh
  have hb := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < p)
    (show (p:ℝ) ≤ ((s:ℝ)+1)^54 by exact_mod_cast h)
  rw [Real.log_pow] at hb
  have hc := Real.log_le_sub_one_of_pos (show 0 < (s:ℝ) + 1 by positivity)
  norm_num at hb
  calc
    _ ≤ (s : ℝ) * (54 * s) := mul_le_mul_of_nonneg_left (by linarith only [hb,hc]) sp.le
    _ ≤ _ := by
      rw [le_div_iff₀ sp]
      have h54 : (54 : ℝ) ≤ s := by linarith only [hh]
      linarith only [mul_le_mul_of_nonneg_left h54 (pow_nonneg sp.le 3)]

lemma log_charge {s v w b : ℝ} (hs : 0 < s) (hv : 0 < v) (hw : 0 < w)
    (h : w = v + b / s) :
    s * Real.log w ≤ s * Real.log v + b / v := by
  have hb := Real.log_le_sub_one_of_pos (div_pos hw hv)
  rw [Real.log_div hw.ne' hv.ne'] at hb
  have ha : s * (w / v - 1) = b / v := by rw [h]; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hb hs.le]

lemma weight_change {m : ℕ} (P : Finset (Fin m)) (s : ℝ)
    (c : ℕ → Fin m → ℕ) (h : ℕ → Fin m → Bool) (t : ℕ)
    (hc : ∀ i, c (t+1) i = c t i + if h t i then 1 else 0) :
    (∑ i ∈ P, (1 + 1/s) ^ c (t+1) i) =
    (∑ i ∈ P, (1 + 1/s) ^ c t i) +
      (∑ i ∈ P, if h t i then (1 + 1/s) ^ c t i else 0) / s := by
  rw [sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hc i]
  cases h t i <;> simp [pow_succ]
  ring

lemma vote_potential {m T : ℕ} (P N : Finset (Fin m))
    (hp : P.Nonempty) (s : ℝ) (hs : 0 < s)
    (c : ℕ → Fin m → ℕ) (h : ℕ → Fin m → Bool)
    (hc0 : ∀ i, c 0 i = 0)
    (hc : ∀ t i, c (t+1) i = c t i + if h t i then 1 else 0)
    (edge : ∀ t < T, let w := fun i => (1+1/s)^c t i
      3/s ≤ (∑ i ∈ N, if h t i then (1:ℝ) else 0) / N.card -
        (∑ i ∈ P, if h t i then w i else 0) / (∑ i ∈ P, w i)) :
    s * Real.log (∑ i ∈ P, (1+1/s)^c T i) + T * (3/s) ≤
      s * Real.log P.card + (∑ i ∈ N, (c T i : ℝ)) / N.card := by
  have pos (t) : 0 < ∑ i ∈ P, (1+1/s)^c t i :=
    sum_pos (fun i _ => by positivity) hp
  induction T with
  | zero => simp [hc0]
  | succ t ih =>
    specialize ih (fun j hj => edge j (by omega))
    have hz := log_charge hs (pos t) (pos (t+1)) (weight_change P s c h t (hc t))
    have hw := edge t (by omega)
    dsimp only at hw
    have hm : (∑ i ∈ N, (c (t+1) i : ℝ)) =
        (∑ i ∈ N, (c t i : ℝ)) + (∑ i ∈ N, if h t i then (1:ℝ) else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      simp only [hc, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hm,add_div, Nat.cast_succ]
    linarith only [ih,hz,hw]

lemma vote_gap {m T : ℕ} (P N : Finset (Fin m)) (s : ℝ) (hs : 0 < s)
    (c : Fin m → ℕ) (hb : ∀ i, c i ≤ T)
    (budget : s * Real.log P.card ≤ T / s)
    (potential : s * Real.log (∑ i ∈ P, (1+1/s)^c i) + T * (3/s) ≤
      s * Real.log P.card + (∑ i ∈ N, (c i : ℝ)) / N.card) :
    ∀ i ∈ P, (c i : ℝ) + T / s ≤ (∑ j ∈ N, (c j : ℝ)) / N.card := by
  intro i hi
  have h := Real.log_le_log (show 0 < (1+1/s)^c i by positivity)
    (single_le_sum (s := P) (f := fun j => (1+1/s)^c j) (fun j _ => by positivity) hi)
  rw [Real.log_pow] at h
  have ha := mul_le_mul_of_nonneg_left (log_price hs) (Nat.cast_nonneg (α := ℝ) (c i))
  have ht := div_le_div_of_nonneg_right (show (c i : ℝ) ≤ T by exact_mod_cast hb i) hs.le
  have h1 := mul_le_mul_of_nonneg_left h hs.le
  simp only [div_eq_mul_inv] at ha ht budget potential h1 ⊢
  linarith only [ha,ht,budget,potential,h1]

-- The threshold for the vote is chosen on the positive side, with ties accepted.
lemma vote_count {m T s k : ℕ} (P N : Finset (Fin m))
    (hp : P.Nonempty) (hn : N.Nonempty) (hs : 0 < s) (ht : 0 < T)
    (hk : s * k ≤ N.card) (c : Fin m → ℕ) (hb : ∀ i, c i ≤ T)
    (g : Fin m → Bool) (hg : ∀ j, g j = true ↔ ∃ i ∈ P, c j ≤ c i)
    (gap : ∀ i ∈ P, (c i : ℝ) + T / (s:ℝ) ≤ (∑ j ∈ N, (c j : ℝ)) / N.card) :
    (N.filter (fun i => g i = true)).card + k ≤ N.card := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image P c hp
  let U := N.filter (fun j => ¬g j = true)
  have hbound : (∑ j ∈ N, (c j : ℝ)) ≤
      N.card * (c x : ℝ) + U.card * (T : ℝ) := by
    calc
      _ ≤ ∑ j ∈ N, ((c x : ℝ) + if ¬g j = true then (T:ℝ) else 0) := by
        apply sum_le_sum
        intro j _
        split
        · exact (show (c j : ℝ) ≤ T by exact_mod_cast hb j).trans
            (le_add_of_nonneg_left (by positivity))
        · next h =>
            obtain ⟨i,hi,hle⟩ := (hg j).mp (not_not.mp h)
            rw [add_zero]
            exact_mod_cast hle.trans (hmax i hi)
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [U]
  have hN : (0:ℝ) < N.card := by exact_mod_cast card_pos.mpr hn
  have hgx := (le_div_iff₀ hN).mp (gap x hx)
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hku : (k:ℝ) ≤ (U.card:ℝ) := by
    apply le_of_mul_le_mul_right _ ht'
    have kh := (le_div_iff₀ hs').mpr (show (k:ℝ) * s ≤ N.card by
      rw [mul_comm]; exact_mod_cast hk)
    have kt := mul_le_mul_of_nonneg_right kh ht'.le
    simp only [div_eq_mul_inv] at hgx kt
    linarith only [hgx,hbound,kt]
  have he : k ≤ U.card := by exact_mod_cast hku
  exact (Nat.add_le_add_left he _).trans_eq (card_filter_add_card_filter_not _)

-- Generalizes the seed-table argument of @MonMothma1ABY in the parent
-- reduction. Queries range over bounded vote counts and a single trial
-- need only succeed with probability 1/s.
lemma table_success {q m b d s z0 : ℕ} {α : Type} [Fintype α]
    (hs : 0 < s) (hm : s * (z0 + 2) ≤ m) (ha : Fintype.card α ≤ 2^z0)
    (p : α → Cube q → Prop)
    (hp : ∀ a, 1 / (s:ℝ) ≤ avg q (fun y => indicator (p a y)))
    (E : Cube b ≃ (Fin m → Cube q) × Cube d) :
    1 / 2 ≤ avg b (fun z => indicator (∀ a, ∃ j, p a ((E z).1 j))) := by
  classical
  let e := 1 / (s:ℝ)
  have sp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have he : 0 ≤ e := by unfold e; positivity
  have he' : e ≤ 1 := by unfold e; rw [div_le_iff₀ (by linarith : (0:ℝ) < s), one_mul]; exact sp
  have heq : 1 ≤ (s:ℝ) * e := by unfold e; rw [mul_one_div, div_self (by linarith)]
  have loss : (Fintype.card α : ℝ) * (1-e)^m ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (show (Fintype.card α : ℝ) ≤ 2^z0 by exact_mod_cast ha)
      (pow_nonneg (sub_nonneg.mpr he') m)).trans (failure_bound he he' heq hm)
  let fail := fun (a : α) (y : Cube q) => indicator (¬p a y)
  have f0 (a) (y) : 0 ≤ fail a y := by simp only [fail, indicator]; split <;> norm_num
  have hsum (a : α) : ∑ y, fail a y ≤ (1-e) * 2^q := by
    have h : (∑ y, fail a y) + ∑ y, indicator (p a y) = (2 : ℝ)^q := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _y : Cube q, (1 : ℝ) := by
          apply sum_congr rfl
          intro y _
          by_cases e : p a y <;> simp [e, fail, indicator]
        _ = _ := by simp [Cube]
    have h' : e * 2^q ≤ ∑ y, indicator (p a y) := (le_div_iff₀ (by positivity : (0 : ℝ) < 2^q)).mp (hp a)
    linarith only [h,h']
  let miss := fun (z : Cube b) (a : α) => ∏ j, fail a ((E z).1 j)
  have hcard : (2 : ℝ)^b = ((2 : ℝ)^q)^m * 2^d := by
    have hc := Fintype.card_congr E
    simp [Cube] at hc
    exact_mod_cast hc
  have hmiss (a) : ∑ z, miss z a ≤ ((1-e) * 2^q)^m * 2^d := by
    let W := fun v : (Fin m → Cube q) × Cube d => ∏ j, fail a (v.1 j)
    have prodEq := Fintype.prod_sum (fun (_ : Fin m) (y : Cube q) => fail a y)
    rw [prod_const, card_univ, Fintype.card_fin] at prodEq
    change (∑ z, W (E z)) ≤ _
    rw [Equiv.sum_comp E W, Fintype.sum_prod_type]
    simp only [W, sum_const, card_univ, Fintype.card_pi_const, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_sum, ← prodEq, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun y _ => f0 a y) (hsum a) _) (by positivity)
  have total : (∑ z, ∑ a, miss z a) ≤ (1/4:ℝ) * 2^b := by
    rw [sum_comm]
    refine (sum_le_sum (fun a _ => hmiss a)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
    calc
      _ = (Fintype.card α : ℝ) * (1-e)^m * 2^b := by rw [hcard]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right loss (by positivity)
  unfold avg
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ∑ z, (1 - ∑ a, miss z a) := by
      rw [sum_sub_distrib]
      have one : (∑ _z : Cube b, (1 : ℝ)) = 2^b := by simp [Cube]
      rw [one]
      linarith only [total, show (0:ℝ) ≤ 2^b by positivity]
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      have pos (a) : 0 ≤ miss z a := prod_nonneg fun j _ => f0 _ _
      by_cases h : ∀ a, ∃ j, p a ((E z).1 j)
      · rw [ind_true h]
        exact sub_le_self _ (sum_nonneg fun a _ => pos a)
      · have h' := h
        push Not at h'
        obtain ⟨a,ha⟩ := h'
        have one : miss z a = 1 := prod_eq_one fun j _ => ind_true (ha j)
        have t := one.ge.trans (single_le_sum (fun i _ => pos i) (mem_univ a))
        simpa [indicator, h] using sub_nonpos.mpr t

lemma query_size {r s : ℕ} (hs : 0 < s) (hr : s^6 ≤ r) :
    Fintype.card (Fin (r^9) → Fin (s^4+1)) ≤ 2^(r^10) := by
  have h : s^4 ≤ r := (Nat.pow_le_pow_right hs (by decide : 4 ≤ 6)).trans hr
  have b : s^4+1 ≤ 2^r := Nat.lt_of_le_of_lt h (Nat.lt_two_pow_self)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc
    _ ≤ (2^r)^(r^9) := Nat.pow_le_pow_left b _
    _ = _ := by rw [← pow_mul, ← pow_succ']

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_g_learn_two_halfspaces_distribution_free_R1.H1 := by
  classical
  rintro ⟨U,V,A,b,K,d,hU,hV,weak⟩ compiler
  obtain ⟨F,G,C,D,hF,hG,compile⟩ := compiler U V A b hU hV
  refine ⟨F,G,C,D,(K+200)^6,(d+1)*6,hF,hG,?_⟩
  intro n B r hn hr hb f xs mask N side W S Q hN data
  obtain ⟨hnr,hr0,hbr⟩ := size_init hb
  obtain ⟨s,e,hsr,hrs,E,run⟩ := compile n B r hn hnr hr0
  have hs := from_sixth hr0 hrs
  have hs0 : 0 < s := by omega
  have hsmall : s ≤ r := (show s ≤ s^6 from by
    simpa using Nat.pow_le_pow_right hs0 (by decide : 1 ≤ 6)).trans hsr
  have hr3 : 0 < r^3 := by positivity
  have hsq : r^3 * r^3 ≤ N.card := by rw [← pow_add]; exact hN
  have hnN : N.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hN)
  let P := univ.filter (fun i => f (xs i) = true)
  obtain ⟨w,v,a,z,hlen,hside,hI⟩ := data
  have hp : P.Nonempty := by
    obtain ⟨l,u,hsize,_⟩ := block_pack N hr3 hsq
    let j : Fin (r^3) := ⟨0,hr3⟩
    by_contra hempty
    apply (hI (l j) (u j) (hsize j).ge).2.2.2
    refine ⟨[((0,1),(0,0))], ?_, ?_⟩
    · intro i hi
      exact False.elim (hempty ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    · intro i _
      norm_num [Q,S]
  specialize weak n B r s hn hs (from_sixth hnr hrs) (from_sixth hbr hrs)
    hsr hrs f xs mask hp hN
  have hw (i) : 0 < S (w,a) i ↔ side w a i := by simp only [S,side]; omega
  have hv (i) : 0 < S (v,z) i ↔ side v z i := by simp only [S,side]; omega
  have hlabel : ∀ i, f (xs i) = true ↔ 0 < S (w,a) i ∧ 0 < S (v,z) i := by
    intro i
    rw [hw, hv, hside]
  have hmany : ∀ a' b' : Bool, ¬ (a' ∧ b') →
      r^3 ≤ (N.filter fun i => decide (0 < S (w,a) i) = a' ∧
        decide (0 < S (v,z) i) = b').card := by
    intro a' b' h'
    apply many_occurrences N hr3 hsq
    intro l u I hsize
    obtain ⟨h00,h10,h01,_⟩ := hI l u hsize
    cases a' <;> cases b'
    · simpa only [decide_eq_false_iff_not, hw, hv] using h00
    · simpa only [decide_eq_false_iff_not, decide_eq_true_eq, hw, hv] using h01
    · simpa only [decide_eq_false_iff_not, decide_eq_true_eq, hw, hv] using h10
    · exact False.elim (h' ⟨rfl,rfl⟩)
  have hquad : ∀ l u : Fin (r^9),
      let I := N.filter (fun i => l ≤ i ∧ i ≤ u)
      r^3 ≤ I.card → ¬ ∃ L, (∀ i ∈ P, 0 < Q L i) ∧ (∀ i ∈ I, Q L i < 0) := by
    intro l u I hsize
    rintro ⟨L,hp',hn'⟩
    exact (hI l u hsize).2.2.2 ⟨L,fun i hi => hp' i (mem_filter.mpr ⟨mem_univ _,hi⟩),hn'⟩
  specialize weak ⟨(w,a),(v,z),hlen,hlabel,hmany,hquad⟩

  let score := fun (c : Fin (r^9) → ℕ) (h : Cube n → Bool) =>
    let wt := fun i => (1 + 1 / (s:ℝ))^c i
    (∑ i ∈ N, if h (xs i) then (1:ℝ) else 0) / N.card -
    (∑ i ∈ P, if h (xs i) then wt i else 0) / (∑ i ∈ P, wt i)
  let T := fun (m : Fin (r^9) → ℕ) (y : Cube (polyBound A b r)) =>
    let output := U (tuple [trainingInput (tuple [unary n,unary B]) f xs,
      List.ofFn mask,vector encNat m,List.ofFn y])
    let u : Cube s := fun i => output[i.val]?.getD false
    fun x : Cube n => (V (tuple [List.ofFn u,List.ofFn x])).head?.getD false
  have trials := rounded_bits hs0 hsmall P N hp xs T weak
  let testBit := fun (c : Fin (r^9) → ℕ) =>
    let wt := fun i => (1 + 1 / (s:ℝ))^c i
    let m := fun i => if i ∈ P then ⌊wt i * r^10 / (∑ j ∈ P, wt j)⌋₊ + 1 else 1
    T m
  let ok := fun (a' : Fin (r^9) → Fin (s^4+1)) (y : Cube (polyBound A b r)) =>
    let c := fun i => (a' i).val
    (∀ x, |score c (fun z => decide (z = x))| < 3 / s) →
    (∀ j k l, |score c (fun z => z j && z k && z l)| < 3 / s) →
    3 / s ≤ |score c (testBit c y)|
  have prob : ∀ a', 1 / (s:ℝ) ≤ avg _ (fun y => indicator (ok a' y)) := by
    intro a'
    let c := fun i => (a' i).val
    by_cases h₀ : ∀ x, |score c (fun z => decide (z = x))| < 3 / s
    · by_cases h₁ : ∀ j k l, |score c (fun z => z j && z k && z l)| < 3 / s
      · refine (trials c h₀ h₁).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sum_le_sum
        intro y _
        have he : ok a' y ↔ 3 / s ≤ |score c (testBit c y)| :=
          ⟨fun ht => ht h₀ h₁,fun ht _ _ => ht⟩
        rw [propext he]
      · apply avg_floor
        intro y
        rw [ind_true (show ok a' y from fun _ h => (h₁ h).elim)]
        rw [div_le_iff₀ (by positivity : (0:ℝ) < s),one_mul]
        exact_mod_cast hs0
    · apply avg_floor
      intro y
      rw [ind_true (show ok a' y from fun h => (h₀ h).elim)]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < s),one_mul]
      exact_mod_cast hs0
  have batch := table_success hs0 (Nat.mul_le_mul_right _ hsmall)
    (query_size hs0 hsr) ok prob E
  refine avg_transfer _ _ ?_ batch
  intro coins good
  obtain ⟨H,hg,hstep⟩ := run f xs mask coins hp hnN
  let L := fun t (x : Cube n) => ((range t).filter fun j => H j x = true).card
  let c := fun t i => L t (xs i)
  have bound (t i) : c t i ≤ t :=
    (card_filter_le _ _).trans (card_range t).le
  have hedge (t : ℕ) (ht : t < s^4) : 3 / s ≤ score (c t) (H t) := by
    by_contra! hbad
    obtain ⟨h₀,h₁,h₂⟩ := hstep t ht hbad
    let a' := fun i => (⟨c t i, Nat.lt_succ_of_le ((bound t i).trans ht.le)⟩ : Fin (s^4+1))
    obtain ⟨j,hj⟩ := good a'
    exact (not_le_of_gt (h₂ j)) (hj h₀ h₁)

  have sp : (0:ℝ) < s := by exact_mod_cast hs0
  have pot := vote_potential (T := s^4) P N hp s sp c (fun t i => H t (xs i))
    (by intro i; simp [c,L]) (tally_succ _) hedge
  have budget : (s:ℝ) * Real.log P.card ≤ ((s^4 : ℕ):ℝ) / s := by
    rw [Nat.cast_pow]
    exact log_budget hs hrs (card_pos.mpr hp) ((card_filter_le _ _).trans (by simp))
  have gap := vote_gap P N s sp (c (s^4)) (bound _) budget pot
  have hk : s * r^3 ≤ N.card := by
    have h : r ≤ r^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 3)
    exact (Nat.mul_le_mul_right _ (hsmall.trans h)).trans hsq
  refine ⟨?_,?_⟩
  · intro i hi
    exact (hg (xs i)).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,le_rfl⟩
  · exact vote_count P N hp hnN hs0 (by positivity : 0 < s^4) hk
      (c (s^4)) (bound _) _ (fun j => hg (xs j)) gap

end OMA.R_g_learn_two_halfspaces_distribution_free_R1_H1_R1
