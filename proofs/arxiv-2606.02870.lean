import OMAStatements.S_arxiv_2606_02870

/-!
arXiv:2606.02870, Theorems 3.1 and 3.3: explicit positive integral points.

Type `B_n` (`n ≥ 3`). Put `t = ⌊n/2⌋`, `s = n - t - 2` (so `t = s+1` or `t = s+2`), `m = t + 2`,
`F = Nat.fib` and `G(s,u) = F(2u+2) F(2s+4) + F(2u) F(2s+5)`. Take
`x₁ = F(n+2)`, `x_i = G(s, m-i)` for `2 ≤ i ≤ m`, `x_i = F(2(n-i)+4)` for `m ≤ i ≤ n`
(the two agree at `i = m`), and `y₁ = F(n+1)`, `y₂ = 2`, `y_m = 5`, `y_i = 3` otherwise.
`G(s,·)` satisfies `G(u+2) + G(u) = 3 G(u+1)` and `F(k+4) + F(k) = 3 F(k+2)`, which give the middle
equations; the junction is `5 F(2s+4) = G(s,1) + F(2s+2)`; the first two equations reduce to
the even Cassini identity `F(2s+1) F(2s+2) = F(2s) F(2s+3) + 1`. Then `x₂ = F(n+1)F(n+2) - 1` is the
largest coordinate. Type `D_n` (`n ≥ 4`) is the `B_{n-1}` point with its first coordinate
doubled: `(x₁, x₁, x₂, …, x_{n-1}; y₁, y₁, y₂, …, y_{n-1})`.
-/

namespace V26Frieze

open Nat OMA.S_arxiv_2606_02870

lemma f3 (k : ℕ) : fib (k+4) + fib k = 3*fib (k+2) := by
  have h : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
  have i : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
  have j : fib (k+2) = fib k + fib (k+1) := fib_add_two
  omega

lemma fx (s : ℕ) : fib (2*s+2) = fib (2*s) + fib (2*s+1) ∧
    fib (2*s+3) = fib (2*s) + 2 * fib (2*s+1) ∧
    fib (2*s+4) = 2 * fib (2*s) + 3 * fib (2*s+1) ∧
    fib (2*s+5) = 3 * fib (2*s) + 5 * fib (2*s+1) ∧
    fib (2*s+6) = 5 * fib (2*s) + 8 * fib (2*s+1) := by
  have h2 : fib (2*s+2) = fib (2*s) + fib (2*s+1) := Nat.fib_add_two
  have h3 : fib (2*s+3) = fib (2*s+1) + fib (2*s+2) := Nat.fib_add_two
  have h4 : fib (2*s+4) = fib (2*s+2) + fib (2*s+3) := Nat.fib_add_two
  have h5 : fib (2*s+5) = fib (2*s+3) + fib (2*s+4) := Nat.fib_add_two
  have h6 : fib (2*s+6) = fib (2*s+4) + fib (2*s+5) := Nat.fib_add_two
  omega

lemma cass (s : ℕ) : fib (2*s+1) * fib (2*s+2) = fib (2*s) * fib (2*s+3) + 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 2*(s+1)+1 = 2*s+3 by ring, show 2*(s+1)+2 = 2*s+4 by ring,
      show 2*(s+1)+3 = 2*s+5 by ring, show 2*(s+1) = 2*s+2 by ring]
    obtain ⟨h2, h3, h4, h5, -⟩ := fx s
    rw [h2, h3] at ih
    rw [h2, h3, h4, h5]
    nlinarith [ih]

def G (s u : ℕ) : ℕ := fib (2*u+2) * fib (2*s+4) + fib (2*u) * fib (2*s+5)

lemma G_zero (s : ℕ) : G s 0 = fib (2*s+4) := by simp [G]

lemma mono (s : ℕ) : Monotone (G s) := by
  intro i j h
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (fib_mono (by omega)))
    (Nat.mul_le_mul_right _ (fib_mono (by omega)))

lemma step (s u : ℕ) : G s (u+2) + G s u = 3*G s (u+1) := by
  have h : fib (2*u+6) + fib (2*u+2) = 3*fib (2*u+4) := f3 (2*u+2)
  simp only [G,mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  nlinarith [congrArg (· * fib (2*s+4)) h, congrArg (· * fib (2*s+5)) (f3 (2*u))]

lemma headEq (s t n : ℕ) (h : t=n/2) (e : s+t+2=n) :
    G s t + 1 = fib (n+1) * fib (n+2) ∧ 2 * G s t = fib (n+2)^2 + G s (t-1) := by
  obtain ⟨h2,h3,h4,h5,h6⟩ := fx s
  have hc := cass s
  rw [h2,h3] at hc
  rcases show (t=s+1 ∧ n=2*s+3) ∨ (t=s+2 ∧ n=2*s+4) by omega with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [G,mul_add,show s+2-1=s+1 by omega,Nat.add_sub_cancel,
      Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul,h6,h5,h4,h2] <;>
    constructor <;> nlinarith

set_option maxHeartbeats 1200000 in
lemma point (n : ℕ) (hn : 3 ≤ n) :
    ∃ x y, IsBnPoint n x y ∧ x 2 = fib (n+1)*fib (n+2)-1 ∧
    ∀ i, 1 ≤ i → i ≤ n → x i ≤ x 2 ∧ y i ≤ x 2 := by
  let t := n/2
  let s := n-t-2
  have ht : t=n/2 := rfl
  have hs : s+t+2=n := by unfold s; omega
  -- Extend the right branch by one entry so the last relation is an interior one.
  let x (i : ℕ) := if i=1 then fib (n+2) else if i≤t+2 then G s (t+2-i)
    else fib (2*(n+1-i)+2)
  let y (i : ℕ) := if i=1 then fib (n+1) else if i=2 then 2 else if i=t+2 then 5 else 3
  have left (i : ℕ) (a : 2 ≤ i) (b : i ≤ t+2) : x i = G s (t+2-i) := by
    simp [x,show i≠1 by omega,b]
  have right (i : ℕ) (a : t+2 ≤ i) : x i = fib (2*(n+1-i)+2) := by
    unfold x
    rw [if_neg (by omega)]
    split
    · rw [show t+2-i=0 by omega,G_zero,show 2*(n+1-i)+2=2*s+4 by omega]
    · rfl
  obtain ⟨e,f⟩ := headEq s t n ht hs
  have x2 : x 2 = G s t := by rw [left 2 (by omega) (by omega),Nat.add_sub_cancel]
  have h1 : 3 ≤ fib (n+1) := fib_mono (show 4 ≤ n+1 by omega)
  have h2 : 5 ≤ fib (n+2) := fib_mono (show 5 ≤ n+2 by omega)
  have upper : fib (n+1) ≤ G s t ∧ fib (n+2) ≤ G s t := by constructor <;> nlinarith
  have bounds (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      0 < x i ∧ 0 < y i ∧ x i ≤ x 2 ∧ y i ≤ x 2 := by
    rw [x2]
    have low : 0 < G s 0 := by rw [G_zero]; exact fib_pos.mpr (by omega)
    have bound : 0 < x i ∧ x i ≤ G s t := by
      unfold x
      split
      · omega
      split
      · exact ⟨low.trans_le (mono s (Nat.zero_le _)),mono s (by omega)⟩
      · refine ⟨fib_pos.mpr (by omega),le_trans ?_ (mono s (Nat.zero_le _))⟩
        rw [G_zero]
        exact fib_mono (by omega)
    unfold y
    split_ifs <;> omega
  have middle (i : ℕ) (a : 3 ≤ i) (b : i ≤ n) : x i*y i = x (i-1)+x (i+1) := by
    unfold y
    rw [if_neg (by omega),if_neg (by omega)]
    rcases lt_trichotomy i (t+2) with p|rfl|p
    · simp (disch := omega) only [if_neg,left]
      rw [show t+2-i=t+1-i+1 by omega,show t+2-(i-1)=t+1-i+2 by omega,
          show t+2-(i+1)=t+1-i by omega,mul_comm,(step s (t+1-i)).symm]
    · rw [if_pos rfl,right _ le_rfl,left _ (by omega) (by omega),right _ (by omega),
        show 2*(n+1-(t+2))+2=2*s+4 by omega,show t+2-(t+2-1)=1 by omega,
        show 2*(n+1-(t+2+1))+2=2*s+2 by omega]
      have one : G s 1 = 3*fib (2*s+4)+fib (2*s+5) := by
        change 3*fib (2*s+4)+1*fib (2*s+5)=_
        rw [one_mul]
      obtain ⟨_,_,h,k,_⟩ := fx s
      rw [one]
      omega
    · simp (disch := omega) only [if_neg,right]
      rw [show 2*(n+1-(i-1))+2=2*(n+1-i)+4 by omega,
          show 2*(n+1-(i+1))+2=2*(n+1-i) by omega,mul_comm,(f3 _).symm]
  refine ⟨x,y,⟨fun i a b => ⟨(bounds i a b).1,(bounds i a b).2.1⟩,?_,?_,
    fun i a b => middle i a (by omega),?_⟩,by omega,fun i a b => (bounds i a b).2.2⟩
  · rw [x2,e,mul_comm]; rfl
  · rw [x2,mul_comm,left 3 (by omega) (by omega),show t+2-3=t-1 by omega]
    exact f
  · have last := middle n hn le_rfl
    rw [right (n+1) (by omega),Nat.sub_self] at last
    exact last

end V26Frieze

open V26Frieze in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02870.main := by
  refine ⟨point,fun n hn => ?_⟩
  obtain ⟨x,y,⟨pos,a,b,c,d⟩,v,m⟩ := point (n-1) (by omega)
  let f (i : ℕ) := max 1 (i-1)
  refine ⟨x ∘ f,y ∘ f,⟨fun i hi h => pos (f i) (by unfold f; omega) (by unfold f; omega),
    a,a,?_,?_,?_⟩,?_,fun i hi h => m (f i) (by unfold f; omega) (by unfold f; omega)⟩
  · rw [sq] at b
    exact b
  · intro i hi h
    simp (disch := omega) only [Function.comp_apply,f,max_eq_right]
    rw [show i+1-1=i-1+1 by omega]
    exact c _ (by omega) (by omega)
  · simp (disch := omega) only [Function.comp_apply,f,max_eq_right]
    exact d
  · rw [show n-1+1=n by omega,show n-1+2=n+1 by omega] at v
    exact v
