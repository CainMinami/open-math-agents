import OMAStatements.S_oeis_a288740_c2

open OMA.S_oeis_a288740_c2
namespace PhaseTwo

abbrev A := [false,true,true]
abbrev B := [false,false,false]
def S : ℕ → List Bool
  | 0 => A
  | k+1 => (S k ++ B) ++ S k ++ (A ++ A)
def W (k : ℕ) := S k ++ B
def F (x : List Bool) := scan (scan (scan (scan x)))
def H (x : List Bool) := scan (true :: scan (true :: scan (true :: scan (true :: x))))

lemma ha (x) : H (A ++ x) = A ++ H x := by rfl
lemma hb (x) : H (B ++ x) = A ++ A ++ A ++ A ++ B ++ F x := by rfl

lemma trans (k) : ∀ x,
    F (S k ++ B ++ x) = W (k+1) ++ F x ∧
    F (S k ++ A ++ A ++ x) = W k ++ S k ++ H x := by
  induction k with
  | zero => intro x; constructor <;> rfl
  | succ k ih =>
    intro x
    have h1 (y) := (ih y).1
    have h2 (y) := (ih y).2
    simp only [List.append_assoc] at h1 h2
    constructor <;> simp only [S, List.append_assoc, h1, h2, ha, hb] <;>
      simp only [W, S, List.append_assoc]

lemma phase (k) : word (4*k+2) = W k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)+2 = 4*k+2+4 by omega]
    change F (word (4*k+2)) = _
    rw [ih, W]
    simpa only [List.append_nil, show F [] = [] by rfl] using (trans k []).1

lemma splitHit {a b n p} (h : hit (a ++ b) n p) :
    hit a n p ∨ ∃ i j, hit b i j ∧ n = a.count true + i ∧ p = a.length + j := by
  obtain ⟨u,v,e,rfl,rfl⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,rfl⟩ | ⟨t,rfl,e'⟩
  · right
    exact ⟨_,_,⟨t,v,rfl,rfl,rfl⟩, by simp [Nat.add_assoc], by simp [Nat.add_assoc]⟩
  · cases t with
    | nil =>
      simp at e'
      subst b
      right
      exact ⟨1,1,⟨[],v,rfl,rfl,rfl⟩,by simp,by simp⟩
    | cons c t =>
      simp at e'
      exact Or.inl ⟨u,t,by rw [← e'.1],rfl,rfl⟩

lemma unique {a n p q} (h : hit a n p) (g : hit a n q) : p = q := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := h
  obtain ⟨w,z,e,hc,rfl⟩ := g
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,f⟩ | ⟨t,rfl,f⟩ <;>
    cases t with
    | nil => simp
    | cons c t =>
      simp at f
      rw [f.1] at hc
      simp at hc

lemma existsHit (a : List Bool) (n : ℕ) (hn : 1 ≤ n) (hc : n ≤ a.count true) :
    ∃ p, hit a n p := by
  induction a generalizing n with
  | nil => simp at hc; omega
  | cons c a ih =>
    by_cases h : c = true ∧ n = 1
    · exact ⟨1,[],a,by rw [h.1]; rfl,by simp [h.2],rfl⟩
    cases c
    · simp at hc
      obtain ⟨p,u,v,rfl,rfl,rfl⟩ := ih n hn hc
      exact ⟨_,false::u,v,rfl,by simp,rfl⟩
    · simp at hc h
      obtain ⟨p,u,v,rfl,e,rfl⟩ := ih (n-1) (by omega) (by omega)
      exact ⟨_,true::u,v,rfl,by simp; omega,rfl⟩

lemma size (k) : (S k).length + 1 = 2 * (S k).count true ∧
    (k+1)^2 ≤ (S k).count true ∧ 4*k+2 ≤ (S k).count true := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [S, List.length_append, List.count_append, show A.length = 3 by rfl,
      show B.length = 3 by rfl, show A.count true = 2 by rfl, show B.count true = 0 by rfl]
    refine ⟨by omega, ?_, by omega⟩
    nlinarith [ih.2.1, ih.2.2]

lemma small {n p} (h : hit A n p) : (n = 1 ∧ p = 2) ∨ (n = 2 ∧ p = 3) := by
  obtain ⟨u,v,e,rfl,rfl⟩ := h
  match u with
  | [] => simp [A] at e
  | [a] => simp [A] at e; simp [e.1]
  | [a,b] => simp [A] at e; simp [e.1,e.2.1]
  | a::b::c::t => simp [A] at e

lemma noB {n p} (h : hit B n p) : False := by
  obtain ⟨u,v,e,_,_⟩ := h
  have : true ∈ B := by rw [e]; simp
  simp [B] at this

lemma extend {k l n p} (le : k ≤ l) (h : hit (W k) n p) : hit (W l) n p := by
  induction le with
  | refl => exact h
  | @step l _ ih =>
    obtain ⟨u,v,e,rfl,rfl⟩ := ih
    change hit (W l ++ S l ++ (A ++ A) ++ B) _ _
    exact ⟨u,v ++ S l ++ (A ++ A) ++ B,by rw [e]; simp,rfl,rfl⟩

lemma total (n : ℕ) (hn : 1 ≤ n) : ∃! p, occurrence n p := by
  obtain ⟨p,h⟩ := existsHit (W n) n hn (by
    rw [W,List.count_append]; have := (size n).2.2; omega)
  refine ⟨p,⟨n,by rw [phase]; exact h⟩,?_⟩
  rintro q ⟨k,g⟩
  rw [phase] at g
  exact unique (extend (le_max_left k n) g) (extend (le_max_right k n) h)

def Good (n p : ℕ) : Prop :=
  1 ≤ n ∧ 2*n ≤ p+1 ∧ 3*n ≤ 2*p ∧ 3*p ≤ 8*n ∧
    (3*p = 8*n ↔ n = 3) ∧ (2*p = 3*n ↔ n = 2)

lemma bounds (k n p : ℕ) (h : hit (S k) n p) :
    Good n p ∧ ∃ t : ℕ, t ≤ k ∧ t^2 ≤ n ∧ p ≤ 2*n + 2*t := by
  induction k generalizing n p with
  | zero =>
    have := small h
    exact ⟨by unfold Good; omega,0,by simp; omega⟩
  | succ k ih =>
    rw [S] at h
    obtain ⟨hl,hs,hc⟩ := size k
    rcases splitHit h with h | ⟨i,j,g,en,ep⟩
    · rcases splitHit h with h | ⟨i,j,g,en,ep⟩
      · rcases splitHit h with h | ⟨_,_,g,_,_⟩
        · obtain ⟨a,t,b,c,d⟩ := ih _ _ h
          exact ⟨a,t,by omega,c,d⟩
        · exact (noB g).elim
      · obtain ⟨a,t,b,c,d⟩ := ih _ _ g
        simp only [List.length_append,List.count_append,show B.length = 3 by rfl,
          show B.count true = 0 by rfl] at en ep
        unfold Good at a ⊢
        have hz : k = 0 → (S k).count true = 2 := by rintro rfl; rfl
        refine ⟨?_,k+1,by omega,by omega,by omega⟩
        by_cases hk : k = 0
        · specialize hz hk
          subst k
          have := small g
          omega
        · omega
    · simp only [List.length_append,List.count_append,show B.length = 3 by rfl,
        show B.count true = 0 by rfl] at en ep
      have aux : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
          (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 6) := by
        rcases splitHit g with g | ⟨u,v,f,e,d⟩
        · exact (small g).imp_right Or.inl
        · change i = 2 + u at e
          change j = 3 + v at d
          have := small f
          omega
      exact ⟨by unfold Good; omega,k+1,by omega,by omega,by omega⟩

lemma estimate {n p} (h : occurrence n p) :
    Good n p ∧ ∃ t : ℕ, t^2 ≤ n ∧ p ≤ 2*n + 2*t := by
  obtain ⟨k,g⟩ := h
  rw [phase,W] at g
  rcases splitHit g with g | ⟨_,_,f,_,_⟩
  · obtain ⟨a,t,_,b,c⟩ := bounds k n p g
    exact ⟨a,t,b,c⟩
  · exact (noB f).elim

end PhaseTwo
open PhaseTwo

theorem OMA.solution : type_of% @OMA.S_oeis_a288740_c2.main := by
  refine ⟨total, ?_, ?_⟩
  · intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (4 / ε^2)
    refine ⟨N,?_⟩
    intro n p hn h
    obtain ⟨⟨a,b,_⟩,t,c,d⟩ := estimate h
    have an : (1:ℝ) ≤ n := by exact_mod_cast a
    have bn : 2*(n:ℝ) ≤ p+1 := by exact_mod_cast b
    have ct : (t:ℝ)^2 ≤ n := by exact_mod_cast c
    have dp : (p:ℝ) ≤ 2*n + 2*t := by exact_mod_cast d
    have pos : (0:ℝ) < n := by linarith
    have big := (div_lt_iff₀ (show 0 < ε^2 by positivity)).mp
      (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
    have sq : 4*(n:ℝ) < (ε*n)^2 := by
      nlinarith only [mul_lt_mul_of_pos_right big pos]
    have one : 1 < ε*n := by nlinarith [mul_pos he pos]
    have two : 2*(t:ℝ) < ε*n := by nlinarith [mul_pos he pos]
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ pos, div_lt_iff₀ pos]
    constructor <;> linarith
  · intro n p h
    obtain ⟨⟨a,_,c,d,e,f⟩,_⟩ := estimate h
    have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have cr : 3*(n:ℝ) ≤ 2*p := by exact_mod_cast c
    have dr : 3*(p:ℝ) ≤ 8*n := by exact_mod_cast d
    have er : 3*(p:ℝ) = 8*n ↔ n = 3 := by exact_mod_cast e
    have fr : 2*(p:ℝ) = 3*n ↔ n = 2 := by exact_mod_cast f
    rw [← er, ← fr]
    refine ⟨?_,?_,?_,?_⟩
    · rw [le_sub_comm, div_le_iff₀ pos]; linarith
    · rw [sub_le_comm, le_div_iff₀ pos]; linarith
    · have idiv := div_mul_cancel₀ (p:ℝ) pos.ne'
      constructor
      · intro h'; linarith [congrArg (fun x : ℝ => x * n) h']
      · intro h'; apply mul_right_cancel₀ pos.ne'; linarith
    · have idiv := div_mul_cancel₀ (p:ℝ) pos.ne'
      constructor
      · intro h'; linarith [congrArg (fun x : ℝ => x * n) h']
      · intro h'; apply mul_right_cancel₀ pos.ne'; linarith
