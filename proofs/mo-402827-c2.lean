import OMAStatements.S_mo_402827_c2
open OMA.S_mo_402827_c2
private lemma tangent (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y^(k+1) + ((k:ℝ)+1)*(x-y)*y^k ≤ x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih hx
    have h' : 0 ≤ ((k:ℝ)+1) * y^k * (x-y)^2 := by positivity
    rw [pow_succ _ (k+1), pow_succ x (k+1)]
    rw [pow_succ y k] at h ⊢
    linarith only [h, h']

private lemma stepBound (k : ℕ) (L U w d a b : ℝ)
    (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : 0 ≤ w)
    (ha : L^k ≤ a*d) (ha' : a*d ≤ U^k)
    (hb : max 0 (L-w) ^ (k+1) ≤ b * (((k:ℝ)+1)*w*d))
    (hb' : b * (((k:ℝ)+1)*w*d) ≤ U^(k+1)) :
    L^(k+1) ≤ (a+b)*(((k:ℝ)+1)*w*d) ∧
    (a+b)*(((k:ℝ)+1)*w*d) ≤ (U+w)^(k+1) := by
  have hw' : 0 ≤ ((k:ℝ)+1)*w := by positivity
  constructor
  · have t := tangent k (max 0 (L-w)) L (by positivity) hl
    have e := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (L-w))
      (show 0 ≤ ((k:ℝ)+1)*L^k by positivity)
    linarith only [t,e,hb,mul_le_mul_of_nonneg_left ha hw']
  · linarith only [tangent k (U+w) U (by positivity) hu, hb',
      mul_le_mul_of_nonneg_left ha' hw']

private lemma weightPos (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
    0 ≤ (weights ps).sum := by
  induction ps with
  | nil => simp [weights]
  | cons p ps ih =>
    have h := (hp p (by simp)).one_le
    have ht := ih (fun q hq => hp q (by simp [hq]))
    exact add_nonneg (Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast h)) ht

private lemma bounds (ps : List ℕ) (n : ℕ) (hn : 0 < n) (hp : ∀ p ∈ ps, Nat.Prime p) :
    Real.log ((n:ℝ)+1) ^ ps.length ≤ (generate ps n).length * denom ps ∧
    (generate ps n).length * denom ps ≤ (Real.log (n:ℝ) + (weights ps).sum)^ps.length := by
  induction ps, n using generate.induct with
  | case1 n => simp [generate, denom, weights]
  | case2 p ps n ih recH =>
    have prime := hp p (by simp)
    have pp := prime.pos
    have ht : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (by simp [h])
    obtain ⟨ha,ha'⟩ := ih hn ht
    have hl : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by simp)
    have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hu := add_nonneg hlog (weightPos ps ht)
    have hw := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
    have hd : denom (p::ps) = ((ps.length:ℝ)+1)*Real.log p*denom ps := by
      simp [denom, weights, Nat.factorial_succ]
      ring
    have hs : (weights (p::ps)).sum = Real.log p + (weights ps).sum := by
      simp [weights]
    rw [generate, List.length_append, Nat.cast_add, List.length_cons, hd, hs,
        ← add_assoc, add_right_comm (Real.log (n:ℝ))]
    apply stepBound _ _ _ _ _ _ _ hl hu hw ha ha'
    all_goals split
    · rename_i h
      have hq := Nat.div_pos h.2 pp
      have t := (recH h hq hp).1
      rw [hd, List.length_cons] at t
      rw [List.length_map]
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) t
      apply max_le (Real.log_nonneg (by simp))
      rw [sub_le_iff_le_add, add_comm, ← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      have hh : n + 1 ≤ p * (n / p + 1) := Nat.lt_mul_div_succ n pp
      rw [mul_comm] at hh
      rw [add_comm 1]
      exact_mod_cast hh
    · rename_i h
      have he : n + 1 ≤ p := by have := prime.one_lt; omega
      rw [max_eq_left (sub_nonpos.mpr (Real.log_le_log (by positivity) (by exact_mod_cast he)))]
      simp
    · rename_i h
      have hq := Nat.div_pos h.2 pp
      have t := (recH h hq hp).2
      rw [hd, List.length_cons, hs] at t
      rw [List.length_map]
      have hsum := weightPos ps ht
      have hlq := Real.log_nonneg (show 1 ≤ ((n/p:ℕ):ℝ) by exact_mod_cast hq)
      refine t.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [← add_assoc, ← Real.log_mul (by positivity) (by positivity)]
      exact add_le_add_left (Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_mul_le_self n p)) _
    · simp only [List.length_nil, Nat.cast_zero, zero_mul]
      exact pow_nonneg hu _

private def supported (ps : List ℕ) (x : ℕ) :=
  0 < x ∧ ∀ q : ℕ, Nat.Prime q → q ∣ x → q ∈ ps

private lemma members (ps : List ℕ) (n : ℕ) (hn : 0 < n) (hp : ∀ p ∈ ps, Nat.Prime p)
    (x : ℕ) : x ∈ generate ps n ↔ x ≤ n ∧ supported ps x := by
  induction ps, n using generate.induct generalizing x with
  | case1 n =>
    rw [generate, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hn, by decide, fun q hq h => (hq.not_dvd_one h).elim⟩
    · rintro ⟨_,_,h⟩
      by_contra he
      obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd he
      simpa using h p hp' hd
  | case2 p ps n ih recH =>
    have prime := hp p (by simp)
    have pp := prime.pos
    have ht : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (by simp [h])
    rw [generate, List.mem_append, ih hn ht]
    constructor
    · rintro (⟨hx,hx',hh⟩ | h)
      · exact ⟨hx,hx',fun q hq hd => List.mem_cons_of_mem _ (hh q hq hd)⟩
      split at h
      · rename_i hg
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        obtain ⟨hy,hy',hh⟩ := (recH hg (Nat.div_pos hg.2 pp) hp y).mp hy
        refine ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le pp).mp hy,
          Nat.mul_pos pp hy', fun q hq hd => ?_⟩
        rcases hq.dvd_mul.mp hd with h|h
        · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq prime).mp h))
        · exact hh q hq h
      · simp at h
    · rintro ⟨hx,hx',hh⟩
      by_cases hd : p ∣ x
      · right
        have hg := And.intro prime.one_lt ((Nat.le_of_dvd hx' hd).trans hx)
        rw [if_pos hg]
        refine List.mem_map.mpr ⟨x/p, ?_, Nat.mul_div_cancel' hd⟩
        exact (recH hg (Nat.div_pos hg.2 pp) hp _).mpr
          ⟨Nat.div_le_div_right hx, Nat.div_pos (Nat.le_of_dvd hx' hd) pp,
            fun q hq h => hh q hq (dvd_trans h (Nat.div_dvd_of_dvd hd))⟩
      · left
        refine ⟨hx,hx',fun q hq h => ?_⟩
        rcases List.mem_cons.mp (hh q hq h) with rfl|h'
        · contradiction
        exact h'

private lemma cap_gt (s : ℕ) : s < limit s := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s

private lemma timesTwo {B m : ℕ} (hb : 2 ≤ B) (hm : smooth B m) (a : ℕ) :
    smooth B (m * 2^a) := by
  refine ⟨Nat.mul_pos hm.1 (by positivity), fun q hq h => ?_⟩
  rcases hq.dvd_mul.mp h with h|h
  · exact hm.2 q hq h
  · exact (Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow h)).trans hb

private lemma scanSpec (s B : ℕ) (hb : 2 ≤ B) (xs : List ℕ)
    (good : ∀ x ∈ xs, smooth B x)
    (cover : ∀ n, s < n → smooth B n → n ≤ limit s → ∃ x ∈ xs, s < x ∧ x ≤ n) :
    IsLeast {n | s < n ∧ smooth B n} (scan s xs) := by
  have base : smooth B (limit s) := by
    simpa [limit] using timesTwo hb (m := 1)
      ⟨by decide, fun q hq h => (hq.not_dvd_one h).elim⟩ (Nat.log 2 s + 1)
  have aux (ys : List ℕ) (hg : ∀ y ∈ ys, smooth B y) :
      s < scan s ys ∧ smooth B (scan s ys) ∧ scan s ys ≤ limit s ∧
      ∀ y ∈ ys, s < y → scan s ys ≤ y := by
    induction ys with
    | nil => simp [scan, cap_gt, base]
    | cons x ys ih =>
      obtain ⟨hs,hm,hl,hy⟩ := ih (fun y h => hg y (by simp [h]))
      rw [scan]
      split
      · rename_i hx
        refine ⟨lt_min hx hs, ?_, (min_le_right _ _).trans hl, ?_⟩
        · rcases le_total x (scan s ys) with h|h
          · rw [min_eq_left h]; exact hg x (by simp)
          · rw [min_eq_right h]; exact hm
        · intro y h hsy
          rcases List.mem_cons.mp h with rfl|h
          · exact min_le_left _ _
          exact (min_le_right _ _).trans (hy y h hsy)
      · refine ⟨hs,hm,hl,fun y h hsy => ?_⟩
        rcases List.mem_cons.mp h with rfl|h
        · contradiction
        exact hy y h hsy
  obtain ⟨hs,hm,hl,hy⟩ := aux xs good
  refine ⟨⟨hs,hm⟩, ?_⟩
  rintro n ⟨hn,h⟩
  rcases le_total (limit s) n with h'|h'
  · exact hl.trans h'
  obtain ⟨x,hx,hxs,hxn⟩ := cover n hn h h'
  exact (hy x hx hxs).trans hxn

private lemma jumpSpec (s m a : ℕ) (hm : 0 < m) (h : s < m * 2^a) :
    s < jump s m ∧ jump s m ≤ m * 2^a := by
  unfold jump
  split
  · rename_i hs
    exact ⟨hs, Nat.le_mul_of_pos_right m (by positivity)⟩
  · rename_i hs
    have hp : 0 < s/m := Nat.div_pos (le_of_not_gt hs) hm
    rw [mul_comm] at h
    have ha := Nat.log_lt_of_lt_pow hp.ne' ((Nat.div_lt_iff_lt_mul hm).mpr h)
    constructor
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hm).mp (cap_gt (s/m))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)

private lemma callBounds (ps : List ℕ) (n : ℕ) :
    0 < (generate ps n).length ∧
    (generate ps n).length ≤ calls ps n ∧
    calls ps n + 1 ≤ (ps.length + 2) * (generate ps n).length := by
  induction ps, n using generate.induct with
  | case1 n => simp [generate, calls]
  | case2 p ps n ih recH =>
    obtain ⟨hpos,hlo,hhi⟩ := ih
    rw [generate, calls, List.length_append, List.length_cons]
    split
    · rename_i h
      obtain ⟨_,hl,hu⟩ := recH h
      rw [List.length_cons] at hu
      rw [List.length_map, Nat.mul_add]
      have he : (ps.length + 1 + 2) * (generate ps n).length =
          (ps.length + 2) * (generate ps n).length + (generate ps n).length := by ring
      omega
    · simp only [List.length_nil, add_zero]
      have he : (ps.length + 1 + 2) * (generate ps n).length =
          (ps.length + 2) * (generate ps n).length + (generate ps n).length := by ring
      omega

private lemma estimate (ps : List ℕ) (s : ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) :
    complexity ps (limit s) (generate ps (limit s)).length := by
  have hn := Nat.zero_lt_of_lt (cap_gt s)
  obtain ⟨hl,hu⟩ := bounds ps _ hn hp
  obtain ⟨_,hc,hc'⟩ := callBounds ps (limit s)
  refine ⟨hc,hc',le_trans (pow_le_pow_left₀ ?_ ?_ _) hl, hu⟩
  · exact Real.log_nonneg (by exact_mod_cast hn)
  · exact Real.log_le_log (by positivity) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_402827_c2.main := by
  intro s B hb
  have oddMem (q : ℕ) : q ∈ oddPrimes B ↔ q ≤ B ∧ 2 < q ∧ Nat.Prime q := by
    simp [oddPrimes]
  have allMem (q : ℕ) : q ∈ primes B ↔ q ≤ B ∧ Nat.Prime q := by
    rw [primes, List.mem_cons, oddMem]
    constructor
    · rintro (rfl|⟨h,_,hp⟩)
      · exact ⟨hb,Nat.prime_two⟩
      · exact ⟨h,hp⟩
    · rintro ⟨h,hp⟩
      have := hp.two_le
      by_cases he : q = 2
      · exact .inl he
      exact .inr ⟨h,by omega,hp⟩
  have ha : ∀ q ∈ primes B, Nat.Prime q := fun q h => ((allMem q).mp h).2
  have ho : ∀ q ∈ oddPrimes B, Nat.Prime q := fun q h => ((oddMem q).mp h).2.2
  have hn := Nat.zero_lt_of_lt (cap_gt s)
  have hf : IsLeast {n | s < n ∧ smooth B n} (scan s (full s B)) := by
    apply scanSpec s B hb
    · intro x hx
      obtain ⟨_,hx',h⟩ := (members _ _ hn ha x).mp hx
      exact ⟨hx',fun q hq hd => ((allMem q).mp (h q hq hd)).1⟩
    · intro x hxs hx hl
      exact ⟨x,(members _ _ hn ha x).mpr ⟨hl,hx.1,fun q hq hd =>
        (allMem q).mpr ⟨hx.2 q hq hd,hq⟩⟩,hxs,le_rfl⟩
  have hj : IsLeast {n | s < n ∧ smooth B n} (scan s (scaled s B)) := by
    apply scanSpec s B hb
    · intro x hx
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,hm',h⟩ := (members _ _ hn ho m).mp hm
      have hs : smooth B m := ⟨hm',fun q hq hd => ((oddMem q).mp (h q hq hd)).1⟩
      unfold jump
      split
      · exact hs
      · exact timesTwo hb hs _
    · intro x hs hx hl
      obtain ⟨a,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hx.1.ne'
      rw [mul_comm] at he
      subst x
      have hd : m ∣ m * 2^a := dvd_mul_right _ _
      have mp : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at hs)
      refine ⟨jump s m, List.mem_map.mpr ⟨m,?_,rfl⟩, jumpSpec s m a mp hs⟩
      refine (members _ _ hn ho m).mpr ⟨(Nat.le_of_dvd hx.1 hd).trans hl,mp,?_⟩
      intro q hq h
      have ne : q ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
      exact (oddMem q).mpr ⟨hx.2 q hq (dvd_trans h hd),lt_of_le_of_ne hq.two_le ne.symm,hq⟩
  refine ⟨hf,hj.unique hf,?_,estimate _ s ha,?_⟩
  · rw [scaled, List.length_map, full, primes, generate, List.length_append]
    have hlim : 2 ≤ limit s := by
      unfold limit
      exact Nat.le_self_pow (by omega) _
    rw [if_pos (show 1 < 2 ∧ 2 ≤ limit s from ⟨by decide,hlim⟩), List.length_map]
    exact Nat.lt_add_of_pos_right (callBounds _ _).1
  · rw [scaled, List.length_map]
    exact estimate _ s ho
