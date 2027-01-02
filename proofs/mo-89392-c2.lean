import OMAStatements.S_mo_89392_c2

open OMA.S_mo_89392_c2
namespace Telescope

private lemma rad (m : ℕ) :
    radius m ^ 2 = 1 - latitude m ^ 2 := by
  have h : latitude m ≤ 1 := by
    unfold latitude
    exact (div_le_iff₀ (by positivity)).2 (by simp)
  have h' : 0 ≤ latitude m := by unfold latitude; positivity
  exact Real.sq_sqrt (by nlinarith)

private lemma unit (m : ℕ) (i : Fin (m+2)) :
    dot (simplex (m+1) i) (simplex (m+1) i) = 1 := by
  induction m with
  | zero =>
    fin_cases i <;> simp [simplex, dot, latitude]
  | succ m ih =>
    cases i using Fin.cases with
    | zero => simp [dot, simplex, Fin.sum_univ_succ]
    | succ i =>
      rw [simplex, Fin.cons_succ, dot, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, neg_mul_neg]
      have e : ∀ j, radius (m+1) * simplex (m+1) i j *
          (radius (m+1) * simplex (m+1) i j) =
          radius (m+1)^2 * (simplex (m+1) i j * simplex (m+1) i j) := by
        intro j; ring
      simp_rw [e]
      rw [← Finset.mul_sum, ← dot, ih, rad]
      ring

private lemma quad (m t x u r y : ℝ) (hm : 0 < m)
    (hr : ((m+1)*r)^2 = (m+1)^2 - 1)
    (hu : u * ((m+1)*r) = (m+1)*t + x)
    (hx : x < t) (hp : 0 < (m+1)*t + x) (hy : y < m^2*u^2) :
    x*x + y < (m+1)^2*t^2 := by
  have h : u^2 * ((m+1)^2-1) = ((m+1)*t+x)^2 := by
    rw [← hr, ← mul_pow, hu]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (m+1)^2 - 1 by nlinarith)
  calc
    _ < (x*x + m^2*u^2) * ((m+1)^2-1) :=
      mul_lt_mul_of_pos_right (by linarith) (by nlinarith)
    _ = x*x*((m+1)^2-1) + m^2*((m+1)*t+x)^2 := by rw [← h]; ring
    _ = (m+1)^2*t^2*((m+1)^2-1) - 2*m*(m+1)*(t-x)*((m+1)*t+x) := by ring
    _ < _ := sub_lt_self _ (by have := sub_pos.mpr hx; positivity)

private lemma energy (m : ℕ) (x : Vec (m+1)) (t : ℝ)
    (h : ∀ i, dot x (simplex (m+1) i) < t) :
    0 < t ∧ dot x x < ((m : ℝ)+1)^2 * t^2 := by
  induction m generalizing t with
  | zero =>
    have a := h 0
    have b := h (Fin.succ 0)
    simp [dot, simplex, latitude] at a b ⊢
    constructor
    · linarith
    · nlinarith [mul_pos (sub_pos.mpr a) (show 0 < t + x 0 by linarith)]
  | succ m ih =>
    let M : ℝ := ↑(m+1 : ℕ) + (1 : ℝ)
    let r := radius (m+1)
    have hM : 1 < M := by unfold M; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m)]
    have hM0 : 0 < M := by linarith
    have hr : (M*r)^2 = M^2 - 1 := by
      rw [mul_pow, show r^2 = 1 - (1/M)^2 from rad (m+1)]
      field_simp
    have hr0 : 0 < M*r := by
      have : 0 ≤ r := Real.sqrt_nonneg _
      nlinarith [mul_nonneg hM0.le this]
    have hx : x 0 < t := by
      simpa [dot, simplex, Fin.sum_univ_succ] using h 0
    let z : Vec (m+1) := fun j => x j.succ
    let u := (M*t + x 0)/(M*r)
    have hz : ∀ i, dot z (simplex (m+1) i) < u := by
      intro i
      have hi := h i.succ
      rw [simplex, Fin.cons_succ, dot, Fin.sum_univ_succ] at hi
      simp only [Fin.cons_zero, Fin.cons_succ] at hi
      simp_rw [show ∀ j, x (Fin.succ j) * (radius (m+1) * simplex (m+1) i j) =
        radius (m+1) * (z j * simplex (m+1) i j) from fun j => by unfold z; ring] at hi
      rw [← Finset.mul_sum, ← dot] at hi
      change x 0 * (-(1/M)) + r * dot z (simplex (m+1) i) < t at hi
      field_simp at hi
      apply (lt_div_iff₀ hr0).2
      linarith
    obtain ⟨hu, hy⟩ := ih z u hz
    have he : u * (M*r) = M*t + x 0 := div_mul_cancel₀ _ hr0.ne'
    have hp : 0 < M*t + x 0 := he ▸ mul_pos hu hr0
    constructor
    · by_contra! ht
      nlinarith
    · rw [dot, Fin.sum_univ_succ]
      have hh := quad (↑(m+1 : ℕ)) t (x 0) u r (dot z z) (by positivity) hr he hx hp
      rw [Nat.cast_add, Nat.cast_one] at hh
      rw [Nat.cast_add, Nat.cast_one]
      exact hh hy

private def Good (a : Layout) : Prop :=
  (∀ i, dot (a.points i) (a.points i) = 1) ∧
  ∀ (x : Vec a.dim) (t : ℝ), (∀ i, dot x (a.points i) < t) →
    dot x x < (a.cost : ℝ) * t^2

private lemma goodBlock (m : ℕ) (hm : 0 < m) : Good (block m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨unit k, ?_⟩
  intro x t h
  change dot x x < (↑((k+1)^2 : ℕ) : ℝ) * t^2
  push_cast
  exact (energy k x t h).2

private lemma splitDot {m n : ℕ} (x y : Vec (m+n)) :
    dot x y = dot (fun i : Fin m => x (Fin.castAdd n i)) (fun i => y (Fin.castAdd n i)) +
      dot (fun i : Fin n => x (Fin.natAdd m i)) (fun i => y (Fin.natAdd m i)) := by
  exact Fin.sum_univ_add (fun i => x i * y i)

private lemma dotZero {d : ℕ} (u : Vec d) : dot u (fun _ => 0) = 0 := by
  simp [dot]

private lemma goodJoin {a b : Layout} (ha : Good a) (hb : Good b) : Good (join a b) := by
  constructor
  · intro i
    change Fin (a.count + b.count) at i
    cases i using Fin.addCases with
    | left i =>
      simpa [join, splitDot, Fin.append_left, Fin.append_right, dotZero] using ha.1 i
    | right i =>
      simpa [join, splitDot, Fin.append_left, Fin.append_right, dotZero] using hb.1 i
  · intro x t h
    have hl := ha.2 (fun j => x (Fin.castAdd b.dim j)) t (fun i => by
      have hi := h (Fin.castAdd b.count i)
      erw [splitDot (m := a.dim) (n := b.dim)] at hi
      simpa [join, Fin.append_left, Fin.append_right, dotZero] using hi)
    have hr := hb.2 (fun j => x (Fin.natAdd a.dim j)) t (fun i => by
      have hi := h (Fin.natAdd a.count i)
      erw [splitDot (m := a.dim) (n := b.dim)] at hi
      simpa [join, Fin.append_left, Fin.append_right, dotZero] using hi)
    change (∑ j : Fin (a.dim+b.dim), x j * x j) < (↑(a.cost + b.cost) : ℝ) * t^2
    rw [Fin.sum_univ_add, Nat.cast_add, add_mul]
    exact add_lt_add hl hr

private lemma buildSpec (d k : ℕ) (hd : k < d) :
    (build d k).dim = d ∧ (build d k).count = d+k+1 ∧
    0 < (build d k).cost ∧ (build d k).cost ≤ d^2 ∧ Good (build d k) := by
  induction k generalizing d with
  | zero =>
    exact ⟨rfl, rfl, show 0 < d^2 by positivity, le_rfl, goodBlock d hd⟩
  | succ k ih =>
    let m := d / (k+2)
    have hm : 0 < m := Nat.div_pos (by omega) (by omega)
    have hmd : m*(k+2) ≤ d := Nat.div_mul_le_self _ _
    have hrest : k < d-m := by nlinarith [Nat.sub_add_cancel (show m ≤ d by nlinarith)]
    obtain ⟨a,b,c,e,g⟩ := ih (d-m) hrest
    rw [build]
    refine ⟨?_, ?_, ?_, ?_, goodJoin (goodBlock m hm) g⟩
    · change m + (build (d-m) k).dim = d
      omega
    · change m+1 + (build (d-m) k).count = d+k.succ+1
      omega
    · change 0 < m^2 + (build (d-m) k).cost
      omega
    · change m^2 + (build (d-m) k).cost ≤ d^2
      have he : d-m+m = d := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) he]

private lemma coverage {a : Layout} (ha : Good a) (hc : 0 < a.cost) :
    covers a.points (1 / Real.sqrt a.cost) := by
  intro x hx
  by_contra! h
  have e := ha.2 x _ h
  rw [hx, div_pow, one_pow, Real.sq_sqrt (by positivity), mul_one_div,
    div_self (by positivity)] at e
  exact lt_irrefl _ e

private lemma pairBound {d : ℕ} (x : Vec d) (h : dot x x = 1)
    (i j : Fin d) (hne : i ≠ j) : x i * x i + x j * x j ≤ 1 := by
  calc
    _ = ∑ k ∈ ({i,j} : Finset (Fin d)), x k * x k := by simp [hne]
    _ ≤ dot x x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_self_nonneg _)
    _ = 1 := h

private lemma upper {d n : ℕ} (hn : n < 2*d) (q : Fin n → Vec d) (t : ℝ)
    (hq : ∀ i, dot (q i) (q i) = 1) (ht : covers q t) : Real.sqrt 2 * t ≤ 1 := by
  by_contra! h
  have ht0 : 0 < t := pos_of_mul_pos_right (by linarith : 0 < Real.sqrt 2 * t)
    (Real.sqrt_nonneg _)
  have hs : 1 < 2*t^2 := by
    rw [← Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ← mul_pow]
    nlinarith
  have hit : ∀ p : Fin d × Bool, ∃ i, t ≤ (if p.2 then q i p.1 else -q i p.1) := by
    rintro ⟨j,b⟩
    let x : Vec d := fun k => if k = j then (if b then 1 else -1) else 0
    have hx : dot x x = 1 := by cases b <;> simp [x, dot]
    obtain ⟨i, hi⟩ := ht x hx
    exact ⟨i, by cases b <;> simpa [x, dot] using hi⟩
  choose f hf using hit
  have hinj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have a := hf (i,b)
    rw [he] at a
    have e := hf (j,c)
    let x := q (f (j,c))
    change t ≤ (if b then x i else -x i) at a
    change t ≤ (if c then x j else -x j) at e
    have eq : i = j := by
      by_contra hne
      have z := pairBound x (hq _) i j hne
      have sq (v : ℝ) (u : Bool) (h : t ≤ if u then v else -v) : t^2 ≤ v*v := by
        have := pow_le_pow_left₀ ht0.le h 2
        cases u <;> simpa [sq] using this
      nlinarith [sq _ b a, sq _ c e]
    rw [eq] at a
    exact Prod.ext eq (show b = c by cases b <;> cases c <;> simp at a e ⊢ <;> linarith)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
  omega

end Telescope
open Telescope

theorem OMA.solution : type_of% @OMA.S_mo_89392_c2.main := by
  intro d n hd hd' hn hn'
  have hk : n-d-1 < d := by omega
  obtain ⟨a,b,c,e,g⟩ := buildSpec d (n-d-1) hk
  have hcov := coverage g c
  refine ⟨a, b.trans (by omega), by unfold design; omega, by unfold design; omega,
    c, e.trans ?_, g.1, hcov, ?_⟩
  · nlinarith
  · intro q t hq ht x hx
    obtain ⟨i,hi⟩ := hcov x hx
    refine ⟨i, le_trans ?_ hi⟩
    rw [Real.sqrt_div (by norm_num), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (upper hn' q t hq ht) (Real.sqrt_nonneg _)
