import OMAStatements.S_oeis_a288169_c2

open OMA.S_oeis_a288169_c2 Filter
namespace GapProof
inductive G where | a | b | c
open G
def d : G → ℕ | a => 4 | b => 7 | c => 8
def sub : G → List G | a => [c] | b => [a,a,b] | c => [a,a,c]
def enc : List G → List Bool
  | [] => []
  | g :: l => List.replicate (d g - 1) false ++ true :: enc l


lemma transcode (l : List G) (x y : List Bool)
    (h : step x = false :: false :: true :: y) :
    step (enc l ++ x) = false :: false :: true :: (enc (l.flatMap sub) ++ y) := by
  induction l with
  | nil => exact h
  | cons g l ih =>
    cases g <;> simp only [enc, List.append_assoc, List.cons_append,
      List.flatMap_cons, sub, List.nil_append, d] at * <;>
      simp [List.replicate_succ, step, ih]

def tail (x : List Bool) : Prop :=
  ∃ y, x = enc [a,a,b] ++ y ∨ x = enc [a,a,c] ++ y ∨ x = enc [c,c] ++ y

lemma advance {x} (h : tail x) :
    ∃ y, step x = false :: false :: true :: y ∧ tail y := by
  obtain ⟨y,h|h|h⟩ := h <;> subst x
  · exact ⟨_, rfl, _, Or.inr (Or.inr rfl)⟩
  · exact ⟨_, rfl, _, Or.inr (Or.inr rfl)⟩
  · exact ⟨_, rfl, _, Or.inr (Or.inl rfl)⟩

def stable (l : List G) := ∀ᶠ t in atTop, ∃ x, tail x ∧
  word t = false :: false :: true :: (enc l ++ x)

lemma seed : stable [b] := by
  have aux (n : ℕ) : ∃ x, word (n+2) = false :: false :: true :: false :: false :: false :: false :: x := by
    induction n with
    | zero => exact ⟨[false], rfl⟩
    | succ n ih =>
      obtain ⟨x,h⟩ := ih
      rw [show n.succ + 2 = (n+2)+1 by omega, word, h]
      exact ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop 4] with t ht
  obtain ⟨x,h⟩ := aux (t-4)
  rw [show t = (t-4+2)+1+1 by omega, word, word, h]
  refine ⟨_, ?_, rfl⟩
  exact ⟨_, Or.inl rfl⟩

lemma grow {l} (h : stable l) : stable (b :: l.flatMap sub) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply eventually_atTop.2
  refine ⟨N+1, fun t ht => ?_⟩
  obtain ⟨x,hx,e⟩ := hN (t-1) (by omega)
  obtain ⟨y,hy,hyy⟩ := advance hx
  refine ⟨y,hyy,?_⟩
  rw [show t = t-1+1 by omega, word, e]
  change false :: false :: true :: false :: false :: false :: false :: step (enc l ++ x) = _
  rw [transcode _ _ _ hy]
  rfl

def credit : G → ℤ | a => -1 | b => 5 | c => 5
def safe : List G → ℤ → ℤ → Prop
  | [], u,v => 0 ≤ u ∧ 0 ≤ v
  | g::l,u,v => 0 ≤ u ∧ 0 ≤ v ∧ safe l (u + credit g) (v + 7 - d g)

lemma expand (l : List G) (u v w z : ℤ) (h : safe l u v)
    (hw : 2 ≤ w) (hz : u ≤ z) : safe (l.flatMap sub) w z := by
  induction l generalizing u v w z with
  | nil => simp [safe] at *; omega
  | cons g l ih =>
    rw [safe] at h
    cases g <;> simp [credit, d] at h <;> simp only [List.flatMap_cons, sub, List.cons_append, List.nil_append, safe, credit, d] <;>
      repeat' first | apply And.intro | omega | (apply ih _ _ _ _ h.2.2 <;> omega)

lemma enough (n : ℕ) : ∃ l, stable l ∧ safe l 0 0 ∧ n ≤ l.length := by
  induction n with
  | zero => exact ⟨[b], seed, by norm_num [safe,credit,d], by simp⟩
  | succ n ih =>
    obtain ⟨l,h,s,e⟩ := ih
    refine ⟨_,grow h,?_,?_⟩
    · rw [safe]
      exact ⟨le_rfl,le_rfl,expand l _ _ _ _ s (by decide) (by decide)⟩
    · have len (r : List G) : r.length ≤ (r.flatMap sub).length := by
        induction r with
        | nil => simp
        | cons g r hr => cases g <;> simp only [List.flatMap_cons, List.length_append, List.length_cons, sub, List.length_nil] <;> omega
      simp only [List.length_cons]
      exact Nat.succ_le_succ (e.trans (len l))

lemma lookup (l : List G) (k p : ℕ) (u v : ℤ) (s : safe l u v)
    (hk : k ≤ l.length) :
    ∃ q : ℕ, p + 4*k ≤ q ∧ (q : ℤ) ≤ p + 7*(k : ℤ) + v ∧
      ∀ x, (p :: places true (p+1) (enc l ++ x))[k]? = some q := by
  induction k generalizing l p u v with
  | zero =>
    have hv : 0 ≤ v := by cases l <;> rw [safe] at s <;> tauto
    exact ⟨p, by omega, by omega, fun _ => rfl⟩
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons g l =>
      rw [safe] at s
      obtain ⟨q,hq,hv,e⟩ := ih l (p+d g) _ _ s.2.2 (by simpa using hk)
      have hd : 4 ≤ d g := by cases g <;> decide
      refine ⟨q, by omega, by omega, fun x => ?_⟩
      cases g <;> exact e x

lemma position (k : ℕ) : ∃ q : ℕ, isPosition (k+1) q ∧
    3 + 4*k ≤ q ∧ q ≤ 3 + 7*k := by
  obtain ⟨l,h,s,hk⟩ := enough k
  obtain ⟨q,hq,hv,e⟩ := lookup l k 3 _ _ s hk
  refine ⟨q, ?_, hq, by omega⟩
  filter_upwards [h] with t ht
  obtain ⟨x,_,hx⟩ := ht
  rw [hx]
  exact e x

end GapProof

theorem OMA.solution : type_of% @OMA.S_oeis_a288169_c2.main := by
  choose f hf using GapProof.position
  refine ⟨fun n => f (n-1), ?_, ?_⟩
  · change f 0 = 3
    have := hf 0
    omega
  intro n hn
  obtain ⟨hp,hl,hu⟩ := hf (n-1)
  rw [Nat.sub_add_cancel hn] at hp
  refine ⟨hp, ?_, ?_⟩
  · have h : (f (n-1) : ℝ) < 7*n := by exact_mod_cast (show f (n-1) < 7*n by omega)
    have hn' : (0 : ℝ) < n := by positivity
    linarith [(div_lt_iff₀ hn').2 h]
  · have hn' : (0 : ℝ) < n := by positivity
    rw [sub_lt_comm, lt_div_iff₀ hn']
    norm_num
    constructor
    · intro h
      by_contra! he
      have e : f (n-1) ≤ 3*n := by omega
      exact (not_lt_of_ge (show (f (n-1) : ℝ) ≤ 3*n by exact_mod_cast e)) h
    · intro h
      exact_mod_cast (show 3*n < f (n-1) by omega)
