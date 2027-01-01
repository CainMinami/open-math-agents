import OMAReductions.R_oeis_a305317_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a305317_R1_H1_R1_H2_R1

/-- Reduce the product bound and put both roots into intervals
narrower than a half of the respective moduli. -/
def H1 : Prop :=
  ∀ t p a b : ℕ, t%2 = 1 → b < a → a+b ≤ 2*t →
    2*a^2 + 2*t^2 = (3*t+1)*p → 2*b^2 + 2*t^2 + p = 3*t*p →
    p ≤ t ∧ 2*a ≤ p+1 ∧ 2*b+1 ≤ p

/-- The two adjacent moduli have no factor four, and their roots
are units. -/
def H2 : Prop :=
  ∀ t m a : ℕ, t%2 = 1 → (2*m = 3*t+1 ∨ 2*m+1 = 3*t) →
    m ∣ a^2 + t^2 → ¬ 4 ∣ m ∧ m.Coprime a

/-- Split a collision at its gcd with the root difference. Both
factors exceed two, including when the modulus is even. The two
cofactors then multiply to the difference of the quotients. -/
def H3 : Prop :=
  ∀ t m a u p q : ℕ, p < q → a+u < m → ¬ 4 ∣ m → m.Coprime a →
    a^2+t^2 = m*p → u^2+t^2 = m*q →
    ∃ k w i j : ℕ, 2 < k ∧ 2 < w ∧ k.Coprime w ∧ m = k*w ∧
      0 < i ∧ 0 < j ∧ a+k*i = u ∧ a+u = w*j ∧ q = p+i*j

/-- Remaining simultaneous divisor search. Each of two consecutive
moduli must have a coprime split and each split must match a factor
pair of the same small even increment. Only one square per modulus
is tested. -/
def H4 : Prop :=
  ∀ t m p d : ℕ, t%2 = 1 → 2*m+1 = 3*t → p%2 = 1 → d%2 = 0 →
    0 < d → p+d ≤ t →
    let hit (N : ℕ) := ∃ k w i j : ℕ, 2 < k ∧ 2 < w ∧ k.Coprime w ∧ N = k*w ∧
      d = i*j ∧ k*i ≤ w*j ∧ w*j < N ∧ k*i+w*j ≤ p+d+1 ∧
      (w*j-k*i)^2 + 4*t^2 = 4*N*p
    ¬ (hit m ∧ hit (m+1))

theorem noLt (bound : H1) (units : H2) (factor : H3) (last : H4)
    (t p q a b u v : ℕ) (ht : t%2 = 1) (op : p%2 = 1) (oq : q%2 = 1)
    (hl : b < a) (hle : a+b ≤ 2*t)
    (ha : 2*a^2 + 2*t^2 = (3*t+1)*p) (hb : 2*b^2 + 2*t^2 + p = 3*t*p)
    (hl' : v < u) (hle' : u+v ≤ 2*t)
    (hu : 2*u^2 + 2*t^2 = (3*t+1)*q) (hv : 2*v^2 + 2*t^2 + q = 3*t*q)
    (pq : p < q) : False := by
  obtain ⟨pt,ap,bp⟩ := bound _ _ _ _ ht hl hle ha hb
  obtain ⟨qt,uq,vq⟩ := bound _ _ _ _ ht hl' hle' hu hv
  let m := 3*t/2
  have em : 2*m+1 = 3*t := by unfold m; omega
  have ep : 2*(m+1) = 3*t+1 := by omega
  have aux (N x y : ℕ) (e : 2*N = 3*t+1 ∨ 2*N+1 = 3*t)
      (l : x+y < N) (s : 2*y ≤ q+1)
      (ex : x^2+t^2=N*p) (ey : y^2+t^2=N*q) :
      ∃ k w i j : ℕ, 2 < k ∧ 2 < w ∧ k.Coprime w ∧ N = k*w ∧
        q-p = i*j ∧ k*i ≤ w*j ∧ w*j < N ∧ k*i+w*j ≤ p+(q-p)+1 ∧
        (w*j-k*i)^2+4*t^2 = 4*N*p := by
    obtain ⟨four,cp⟩ := units t N x ht e ⟨p,ex⟩
    obtain ⟨k,w,i,j,hk,hw,co,hN,_,_,hx,hy,hd⟩ :=
      factor t N x y p q pq l four cp ex ey
    refine ⟨k,w,i,j,hk,hw,co,hN,by omega,by omega,by omega,by omega,?_⟩
    rw [show w*j-k*i = 2*x by omega]
    linarith only [ex]
  apply last t m p (q-p) ht em op (by omega) (by omega) (by omega)
  constructor
  · rw [← em] at hb hv
    have fb : b^2+t^2=m*p := by linarith only [hb]
    have fv : v^2+t^2=m*q := by linarith only [hv]
    exact aux m b v (Or.inr em) (by omega) (by omega) fb fv
  · rw [← ep] at ha hu
    have fa : a^2+t^2=(m+1)*p := by linarith only [ha]
    have fu : u^2+t^2=(m+1)*q := by linarith only [hu]
    exact aux (m+1) a u (Or.inl ep) (by omega) uq fa fu

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305317_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 t ht fits p q hp hq
  obtain ⟨op,a,b,l,s,e,f⟩ := hp
  obtain ⟨oq,u,v,l',s',e',f'⟩ := hq
  rcases lt_trichotomy p q with h|h|h
  · exact (noLt h1 h2 h3 h4 t p q a b u v ht op oq l s e f l' s' e' f' h).elim
  · exact h
  · exact (noLt h1 h2 h3 h4 t q p u v a b ht oq op l' s' e' f' l s e f h).elim

end OMA.R_oeis_a305317_R1_H1_R1_H2_R1

