import OMAStatements.S_oeis_a257310

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a257310 Nat

def G (n : ℕ) := ∀ d ∈ digits 10 n, 2 ≤ d ∧ d ≤ 5

lemma E {n} (h : 0 < n) : digits 10 n = n%10 :: digits 10 (n/10) := digits_def' (by norm_num) h

lemma g {n} (h : G n) : G (n/10) ∧ (n = 0 ∨ 2 ≤ n%10 ∧ n%10 ≤ 5) := by
  cases n
  · simp [G]
  · rw [G, E (by omega)] at h; simp_all [G]

lemma s {n d} (h : d ∈ digits 10 (n/10)) : d ∈ digits 10 n := by
  cases n
  · simp at h
  · rw [E (by omega)]; exact .tail _ h

lemma m {n d} (h : 0 < n) (r : n%10 = d) : d ∈ digits 10 n := by subst r; rw [E h]; exact .head _

lemma L n t (a : 10 ≤ n) (b : n^2 ≤ t) (c : t < (n+1)^2) (d : G n) (e : G t) : 2 ∈ digits 10 (n/10) := by
  have := (g d).2; have := (g (g d).1).2; have := g (g (g e).1).1; have := (g this.1).2
  by_cases h : n < 100
  · suffices n/10 = 2 by simp [this]
    interval_cases n <;> omega
  · have : 100*(n/10)^2 ≤ n^2 := by nlinarith [Nat.pow_le_pow_left (Nat.div_mul_le_self n 10) 2]
    have : (n+1)^2 ≤ 100*(n/10+1)^2 := by nlinarith [Nat.lt_div_mul_add (a := n) (b := 10) (by norm_num)]
    exact s (L _ (t/10/10) (by omega) (by omega) (by omega) (g d).1 (g (g e).1).1)

lemma F t q v (e : 9*q+24*t+10 = 10*(v*(9*t^2+6*t+1))) (c : 2 ≤ v*(3*t+1)) (a : G t) (b : G q) : False := by
  have := g a; have := g b
  have : 0 < q := by nlinarith
  have : t%10 = 0 ∨ t%10 = 2 ∨ t%10 = 3 ∨ t%10 = 4 ∨ t%10 = 5 := by omega
  have h1 : t = 10*(t/10)+3 := by omega
  have h2 : q = 10*(q/10)+2 := by omega
  rw [h1, h2] at e; rw [h1] at c
  exact F (t/10) _ (10*v) (by linarith) (by linarith) (g a).1 (g b).1

lemma R {n} (a : 10 ≤ n) : P n ↔ Q n := by
  refine ⟨fun ⟨⟨h, _⟩, k, _⟩ => ⟨by omega, h, k⟩, fun ⟨_, h, k⟩ => ?_⟩
  have l := L n _ a le_rfl (by nlinarith) h k
  have ⟨h1, h2⟩ := g h; have ⟨k1, k2⟩ := g k
  have e := congrArg (·^2) (Nat.div_add_mod n 10); ring_nf at e
  rcases (by omega : n%10 = 2 ∨ n%10 = 3 ∨ n%10 = 4 ∨ n%10 = 5) with r|r|r|r <;> rw [r] at e
  · exact (F _ _ 1 (by omega) (by omega) h1 k1).elim
  · omega
  · omega
  · exact ⟨⟨h, s l, m (by omega) r⟩, k, s (m (by omega) (by omega)), m (by omega) (by omega)⟩

instance : DecidablePred P := fun _ => by unfold P D; infer_instance
instance : DecidablePred Q := fun _ => by unfold Q; infer_instance

lemma c : count P 10 = 0 ∧ count Q 10 = 2 := by decide

lemma C {x} (h : 10 ≤ x) : count Q x = count P x + 2 := by
  obtain ⟨b, rfl⟩ := exists_add_of_le h; rw [count_add, count_add, c.1, c.2]; simp [R, add_comm]

-- The sInf formula also handles a finite sequence beyond its last term.
lemma nthSet (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    nth p k = sInf {x | p x ∧ k ≤ count p x} := by
  rw [nth_eq_sInf]
  congr 1
  ext x
  exact and_congr_right fun h =>
    ⟨fun a => le_of_not_gt fun b => by simpa [nth_count h] using a _ b,
     fun a _ b => nth_lt_of_lt_count (b.trans_le a)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a257310.main := by
  intro n hn
  rw [nthSet,nthSet]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  rcases lt_or_ge x 10 with hx|hx
  · have := c
    constructor <;> rintro ⟨u,v⟩ <;> have := count_strict_mono u hx <;> omega
  · rw [R hx, C hx]
    exact and_congr_right fun _ => by omega
