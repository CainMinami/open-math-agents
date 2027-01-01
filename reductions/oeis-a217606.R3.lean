import OMAStatements.S_oeis_a217606

-- Credit: @djinyus
-- Source: https://oeis.org/A217606
-- The saturation observation also uses the greedy idea of R2 (@kkvirani).
/-!
Replace the question about the trajectory by two questions about primes alone.
When the walk first crosses X, every eligible neighbor of the lower
endpoint up to X has already occurred. If p is missing, all its visited
neighbors are confined to a finite prefix. It therefore suffices to find
one suitable scale for each prescribed lower bound on a common neighbor.
-/

namespace OMA.R_oeis_a217606_R3
open OMA.S_oeis_a217606

-- The list identities and residue lemmas below are adapted from R1.
-- Credit: @tarnhold
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d57ee6560980d7c19103eaa44c19dcad00c4dc45/reductions/oeis-a217606.R1.lean
private lemma getLastD_append_singleton (l : List ℕ) (x d : ℕ) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih

private lemma a_zero : a 0 = 13 := rfl

private lemma a_succ (n : ℕ) :
    a (n + 1) =
      sInf {p : ℕ | p.Prime ∧ 3 < p ∧ p ∉ terms n ∧
        ((p + a n) / 2).Prime} := by
  unfold a
  rw [terms, getLastD_append_singleton]

private lemma terms_succ_eq (n : ℕ) :
    terms (n + 1) =
      terms n ++ [a (n + 1)] := by
  rw [a_succ, terms]
  rfl

private lemma mem_terms_iff (n x : ℕ) :
    x ∈ terms n ↔ ∃ k ≤ n, a k = x := by
  induction n with
  | zero =>
    simp only [terms, List.mem_singleton, Nat.le_zero, exists_eq_left]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | succ n ih =>
    rw [terms_succ_eq, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨k, hkn, hk⟩ | rfl)
      · exact ⟨k, by omega, hk⟩
      · exact ⟨n + 1, le_refl _, rfl⟩
    · rintro ⟨k, hkn1, hk⟩
      rcases eq_or_lt_of_le hkn1 with rfl | hlt
      · exact Or.inr hk.symm
      · exact Or.inl ⟨k, by omega, hk⟩

private lemma prime_gt_three_mod_twelve {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have hp2 : ¬ 2 ∣ p := fun h2 => by
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have hp3' : ¬ 3 ∣ p := fun h3 => by
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
  omega

private lemma not_prime_of_dvd_gt {m d : ℕ} (hd : d ∣ m) (hd1 : 1 < d) (hdm : d < m) :
    ¬ m.Prime := by
  intro hm
  rcases hm.eq_one_or_self_of_dvd d hd with h | h <;> omega

private lemma mod_twelve_lock {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (_hq : q.Prime) (hq3 : 3 < q) (hq1 : q % 12 = 1)
    (hmid : ((p + q) / 2).Prime) :
    p % 12 = 1 := by
  have hq13 : 13 ≤ q := by omega
  rcases prime_gt_three_mod_twelve hp hp3 with h1 | h5 | h7 | h11
  · exact h1
  · exfalso
    have hdvd : 3 ∣ (p + q) / 2 := ⟨2 * (p / 12 + q / 12) + 1, by omega⟩
    exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid
  · exfalso
    have hdvd : 2 ∣ (p + q) / 2 := ⟨3 * (p / 12 + q / 12) + 2, by omega⟩
    exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid
  · exfalso
    have hdvd : 2 ∣ (p + q) / 2 := ⟨3 * (p / 12 + q / 12) + 3, by omega⟩
    exact not_prime_of_dvd_gt hdvd (by omega) (by omega) hmid


private lemma list_bound {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · exact (ih hm).trans (Nat.le_add_left _ _)

private lemma chosen_le {p n : ℕ} (hp : p.Prime) (hg : 3 < p)
    (hu : p ∉ terms n) (he : ((p + a n) / 2).Prime) : a (n+1) ≤ p := by
  rw [a_succ]
  exact Nat.sInf_le (show p ∈ {q : ℕ | q.Prime ∧ 3 < q ∧ q ∉ terms n ∧
    ((q + a n) / 2).Prime} from ⟨hp,hg,hu,he⟩)

-- All values up to b that will ever appear already occur in some prefix.
private lemma cutoff (b : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j : ℕ, a j ≤ b → a j ∈ terms i := by
  induction b with
  | zero =>
    by_cases h : ∃ k, a k = 0
    · obtain ⟨k,hk⟩ := h
      exact ⟨k, fun i hi j hj => (mem_terms_iff _ _).mpr ⟨k,hi, by omega⟩⟩
    · exact ⟨0, fun _ _ j hj => (h ⟨j, by omega⟩).elim⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ k, a k = b+1
    · obtain ⟨k,hk⟩ := h
      refine ⟨max N k, ?_⟩
      intro i hi j hj
      rcases hj.eq_or_lt with he | lt
      · exact (mem_terms_iff _ _).mpr ⟨k, by omega, hk.trans he.symm⟩
      · exact hN i (by omega) j (by omega)
    · refine ⟨N, fun i hi j hj => hN i hi j ?_⟩
      have ne : a j ≠ b+1 := fun e => h ⟨j,e⟩
      omega

-- Local infinitude for the prime-mean graph.
def H1 : Prop :=
  ∀ x : ℕ, x.Prime → x % 12 = 1 → ∀ b : ℕ, ∃ y > b, y.Prime ∧ ((y+x)/2).Prime

-- At a suitable cut, each lower endpoint of a crossing edge has a
-- common neighbor with p in the specified interval.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 1 → ∀ b : ℕ, ∃ X ≥ 13, b < X ∧
    ∀ x : ℕ, x.Prime → x % 12 = 1 → x ≤ X →
      (∃ y > X, y.Prime ∧ ((y+x)/2).Prime) →
      ∃ q > b, 3 < q ∧ q ≤ X ∧ q.Prime ∧ ((q+x)/2).Prime ∧ ((p+q)/2).Prime

theorem walk (h : H1) (n : ℕ) :
    (a n).Prime ∧ 3 < a n ∧ a n % 12 = 1 ∧
      (a (n+1)).Prime ∧ 3 < a (n+1) ∧ a (n+1) ∉ terms n ∧
        ((a (n+1) + a n)/2).Prime := by
  have step (i : ℕ) (hp : (a i).Prime) (hm : a i % 12 = 1) :
      (a (i+1)).Prime ∧ 3 < a (i+1) ∧ a (i+1) ∉ terms i ∧
        ((a (i+1) + a i)/2).Prime := by
    obtain ⟨y,hy,yp,ye⟩ := h (a i) hp hm ((terms i).sum+3)
    have fresh : y ∉ terms i := fun mem => by have := list_bound mem; omega
    rw [a_succ]
    exact Nat.sInf_mem (show {q : ℕ | q.Prime ∧ 3 < q ∧ q ∉ terms i ∧
      ((q + a i)/2).Prime}.Nonempty from ⟨y,yp,by omega,fresh,ye⟩)
  induction n with
  | zero => exact ⟨by rw [a_zero]; decide, by rw [a_zero]; decide,
      by rw [a_zero], step 0 (by rw [a_zero]; decide) (by rw [a_zero])⟩
  | succ n ih =>
    obtain ⟨hp,hg,hm,hq,hl,_,he⟩ := ih
    have hr := mod_twelve_lock hq hl hp hg hm he
    exact ⟨hq,hl,hr,step _ hq hr⟩

theorem crossing (h : H1) (X : ℕ) (hx : 13 ≤ X) :
    ∃ i : ℕ, a i ≤ X ∧ X < a (i+1) := by
  by_contra! no
  have all (i : ℕ) : a i ≤ X := by
    induction i with
    | zero => rwa [a_zero]
    | succ i ih => exact no i ih
  obtain ⟨N,hN⟩ := cutoff X
  exact (walk h N).2.2.2.2.2.1 (hN N le_rfl _ (all (N+1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217606.main := by
  intro h edges p hp hm
  by_contra! miss
  obtain ⟨N,hN⟩ := cutoff p
  obtain ⟨X,hx,_,hh⟩ := edges p hp hm (terms N).sum
  obtain ⟨i,hi,hy⟩ := crossing h X hx
  obtain ⟨xp,_,xm,yp,_,_,ye⟩ := walk h i
  obtain ⟨q,hq,h3,hxq,qp,qe,pe⟩ := hh _ xp xm hi ⟨_,hy,yp,ye⟩
  have used : q ∈ terms i := by
    by_contra fresh
    exact hy.not_ge ((chosen_le qp h3 fresh qe).trans hxq)
  obtain ⟨j,_,rfl⟩ := (mem_terms_iff _ _).mp used
  have late : N ≤ j := by
    by_contra! early
    exact hq.not_ge (list_bound ((mem_terms_iff _ _).mpr ⟨j,early.le,rfl⟩))
  have free : p ∉ terms j := by
    intro mem
    obtain ⟨k,_,eq⟩ := (mem_terms_iff _ _).mp mem
    exact miss k eq
  have p3 : 3 < p := by have := hp.two_le; omega
  have le := chosen_le hp p3 free pe
  exact (walk h j).2.2.2.2.2.1 (hN j late _ le)

end OMA.R_oeis_a217606_R3
