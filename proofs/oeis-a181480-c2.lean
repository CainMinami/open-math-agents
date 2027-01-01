import OMAStatements.S_oeis_a181480_c2

namespace OMA.S_oeis_a181480_c2

open Finset

@[simp] lemma outer_nil : outer [] = 0 := rfl
@[simp] lemma outer_cons (a : Shape) (t) : outer (a :: t) = a := rfl

lemma bound {t : List Shape} (h : Tableau t) : outer t t.length = 0 := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := h
    exact Nat.eq_zero_of_le_zero ((hb t.length).1.trans_eq (ih ht))

/- The reversible local rule for a square of a growth diagram.
The two intermediate shapes are a and b. -/
def lower (a b u : Shape) : Shape := fun i =>
  min (a i) (b i) + max (a (i+1)) (b (i+1)) - u (i+1)

def digit (a b u : Shape) := u 0 - max (a 0) (b 0)

def upper (a b c : Shape) (d : ℕ) : Shape
  | 0 => max (a 0) (b 0) + d
  | i+1 => min (a i) (b i) + max (a (i+1)) (b (i+1)) - c i

lemma down {a b u : Shape} (ha : Strip a u) (hb : Strip b u) :
    Strip (lower a b u) a ∧ Strip (lower a b u) b ∧
    upper a b (lower a b u) (digit a b u) = u := by
  have h (i : ℕ) : max (a (i+1)) (b (i+1)) ≤ lower a b u i ∧
      lower a b u i ≤ min (a i) (b i) := by
    have := ha i
    have := hb i
    have := ha (i+1)
    have := hb (i+1)
    unfold lower
    omega
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · specialize h i
    omega
  · specialize h i
    omega
  · funext i
    cases i with
    | zero =>
      have := ha 0
      have := hb 0
      simp only [upper, digit]
      omega
    | succ i =>
      have := ha i
      have := hb i
      simp only [upper, lower]
      omega

lemma up {a b c : Shape} (ha : Strip c a) (hb : Strip c b) (d : ℕ) :
    Strip a (upper a b c d) ∧ Strip b (upper a b c d) ∧
    lower a b (upper a b c d) = c ∧ digit a b (upper a b c d) = d := by
  have h (i : ℕ) : max (a (i+1)) (b (i+1)) ≤ upper a b c d (i+1) ∧
      upper a b c d (i+1) ≤ min (a i) (b i) := by
    have := ha i
    have := hb i
    rw [upper]
    omega
  have g (i : ℕ) : max (a i) (b i) ≤ upper a b c d i := by
    cases i with
    | zero => rw [upper]; omega
    | succ i => exact (h i).1
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · specialize h i
    specialize g i
    omega
  · specialize h i
    specialize g i
    omega
  · funext i
    have := ha i
    have := hb i
    simp only [lower, upper]
    omega
  · simp [digit, upper]

lemma balance {a b u : Shape} (ha : Strip a u) (hb : Strip b u) (k : ℕ) :
    area (k+1) u + area k (lower a b u) =
      area k a + area k b + max (a k) (b k) + digit a b u := by
  induction k with
  | zero =>
    have := ha 0
    have := hb 0
    simp [area, digit]
    omega
  | succ k ih =>
    have ha' := ha k
    have hb' := hb k
    have step (x : Shape) (j : ℕ) : area (j+1) x = area j x + x j :=
      sum_range_succ _ _
    rw [step u (k+1), step (lower a b u) k, step a k, step b k]
    unfold lower at *
    omega

/- Slide a removable horizontal strip back through the chain. Each
square emits a number, and their sum is the size of the strip.
The new chain ends at b. The inverse slides the strip forward. -/
def pull (b : Shape) : List Shape → List Shape × List ℕ
  | [] => ([], [])
  | u :: t =>
    let r := pull (lower (outer t) b u) t
    (b :: r.1, digit (outer t) b u :: r.2)

def push : List Shape → List ℕ → List Shape
  | b :: s, d :: ds =>
    let t := push s ds
    upper (outer t) b (outer s) d :: t
  | _, _ => []

lemma pull_spec {t : List Shape} (ht : Tableau t) (b : Shape) (hb : Strip b (outer t)) :
    ∃ s ds, pull b t = (s, ds) ∧ Tableau s ∧ outer s = b ∧
      s.length = t.length ∧ ds.length = t.length ∧
      area t.length (outer t) = area t.length b + ds.sum ∧ push s ds = t := by
  induction t generalizing b with
  | nil =>
    have e : b = 0 := funext fun i => Nat.eq_zero_of_le_zero (hb i).2
    subst b
    exact ⟨[], [], rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩
  | cons u t ih =>
    obtain ⟨ha, ht⟩ := ht
    rw [outer_cons] at hb
    obtain ⟨hc, hc', hu⟩ := down ha hb
    obtain ⟨s, ds, he, hs, ho, hl, hd, hw, hp⟩ := ih ht _ hc
    refine ⟨b :: s, digit (outer t) b u :: ds, ?_, ⟨ho.symm ▸ hc', hs⟩,
      rfl, by simp [hl], by simp [hd], ?_, ?_⟩
    · simp [pull, he]
    · have h := balance ha hb t.length
      rw [bound ht, max_eq_right (Nat.zero_le _)] at h
      have step : area (t.length+1) b = area t.length b + b t.length :=
        sum_range_succ _ _
      rw [List.length_cons, outer_cons, step, List.sum_cons]
      omega
    · simp [push, hp, ho, hu]

lemma push_spec {s : List Shape} (hs : Tableau s) (ds : List ℕ)
    (hl : ds.length = s.length) :
    ∃ t, Tableau t ∧ Strip (outer s) (outer t) ∧ t.length = s.length ∧
      pull (outer s) t = (s, ds) := by
  induction s generalizing ds with
  | nil =>
    simp at hl
    subst ds
    exact ⟨[], trivial, fun _ => ⟨le_rfl, le_rfl⟩, rfl, rfl⟩
  | cons b s ih =>
    obtain ⟨hb, hs⟩ := hs
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      obtain ⟨t, ht, hc, he, hp⟩ := ih hs ds hl
      obtain ⟨ha, hb', hlo, hd⟩ := up hc hb d
      exact ⟨upper (outer t) b (outer s) d :: t, ⟨ha, ht⟩, hb',
        by simp [he], by simp [pull, hlo, hd, hp]⟩

def pairs : ℕ → ℕ
  | 0 => 0
  | k+1 => k + pairs k

/- Reflect the last step across the diagonal, using the same
intermediate shape twice. The corner digit contributes once.
Sliding the resulting strip through the remaining k steps gives
k more digits, each contributing twice by the balance identity. -/
def encode : ℕ → List Shape → List ℕ × List ℕ
  | k+1, u :: t =>
    let a := outer t
    let r := pull (lower a a u) t
    let p := encode k r.1
    (digit a a u :: p.1, r.2 ++ p.2)
  | _, _ => ([], [])

def decode : ℕ → List ℕ → List ℕ → List Shape
  | k+1, d :: xs, ys =>
    let s := decode k xs (ys.drop k)
    let t := push s (ys.take k)
    upper (outer t) (outer t) (outer s) d :: t
  | _, _, _ => []

lemma encode_spec (k : ℕ) {l : List Shape} (h : Tableau l) (hl : l.length = k) :
    ∃ xs ys, encode k l = (xs, ys) ∧ xs.length = k ∧ ys.length = pairs k ∧
      xs.sum + 2 * ys.sum = area k (outer l) ∧ decode k xs ys = l := by
  induction k generalizing l with
  | zero =>
    simp at hl
    subst l
    exact ⟨[], [], rfl, rfl, rfl, by simp [area], rfl⟩
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons u t =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      obtain ⟨ha, ht⟩ := h
      obtain ⟨hc, _, hu⟩ := down ha ha
      obtain ⟨s, ds, he, hs, ho, hlen, hd, hw, hp⟩ := pull_spec ht _ hc
      obtain ⟨xs, ys, henc, hx, hy, hsx, hdec⟩ := ih hs (hlen.trans hl)
      refine ⟨digit (outer t) (outer t) u :: xs, ds ++ ys, ?_,
        by simp [hx], by simp [hd, hl, hy, pairs], ?_, ?_⟩
      · simp [encode, he, henc]
      · have bal := balance ha ha t.length
        rw [bound ht, max_self] at bal
        rw [hl] at bal hw
        rw [ho] at hsx
        rw [List.sum_cons, List.sum_append, outer_cons]
        omega
      · have take : (ds ++ ys).take k = ds := by
          simpa only [hd, hl] using (List.take_left (l₁ := ds) (l₂ := ys))
        have drop : (ds ++ ys).drop k = ys := by
          simpa only [hd, hl] using (List.drop_left (l₁ := ds) (l₂ := ys))
        simp [decode, take, drop, hdec, hp, ho, hu]

lemma encode_surj (k : ℕ) (xs ys : List ℕ) (hx : xs.length = k)
    (hy : ys.length = pairs k) :
    ∃ l, Tableau l ∧ l.length = k ∧ encode k l = (xs, ys) := by
  induction k generalizing xs ys with
  | zero =>
    simp [pairs] at hx hy
    subst xs
    subst ys
    exact ⟨[], trivial, rfl, rfl⟩
  | succ k ih =>
    cases xs with
    | nil => simp at hx
    | cons d xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      rw [pairs] at hy
      obtain ⟨s, hs, hl, he⟩ := ih xs (ys.drop k) hx (by rw [List.length_drop, hy]; omega)
      obtain ⟨t, ht, hc, hlen, hp⟩ := push_spec hs (ys.take k)
        (by rw [List.length_take, hy, hl]; omega)
      obtain ⟨ha, _, hlo, hd⟩ := up hc hc d
      refine ⟨upper (outer t) (outer t) (outer s) d :: t, ⟨ha, ht⟩,
        by simp [hlen, hl], ?_⟩
      simp [encode, hlo, hd, hp, he]

def terms (n : ℕ) (l : {t : List Shape // Tableau t ∧ t.length = 8 ∧
    area 8 (outer t) = n}) : Expansion n :=
  ⟨encode 8 l.val, by
    obtain ⟨xs, ys, he, hx, hy, hw, _⟩ := encode_spec 8 l.property.1 l.property.2.1
    rw [he]
    exact ⟨hx, hy, hw.trans l.property.2.2⟩⟩

lemma recover (n : ℕ) (l : {t : List Shape // Tableau t ∧ t.length = 8 ∧
    area 8 (outer t) = n}) :
    decode 8 (terms n l).val.1 (terms n l).val.2 = l.val := by
  obtain ⟨xs, ys, he, _, _, _, hd⟩ := encode_spec 8 l.property.1 l.property.2.1
  simp only [terms, he]
  exact hd

end OMA.S_oeis_a181480_c2

open OMA.S_oeis_a181480_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a181480_c2.main := by
  intro n
  refine ⟨Equiv.ofBijective (terms n) ⟨?_, ?_⟩⟩
  · intro l m h
    apply Subtype.ext
    rw [← recover n l, ← recover n m, h]
  · rintro ⟨⟨xs, ys⟩, hx, hy, hw⟩
    change xs.length = 8 at hx
    change ys.length = pairs 8 at hy
    change xs.sum + 2 * ys.sum = n at hw
    obtain ⟨l, ht, hl, he⟩ := encode_surj 8 xs ys hx hy
    obtain ⟨a, b, hab, _, _, harea, _⟩ := encode_spec 8 ht hl
    rw [he] at hab
    cases hab
    exact ⟨⟨l, ht, hl, harea.symm.trans hw⟩, Subtype.ext he⟩
