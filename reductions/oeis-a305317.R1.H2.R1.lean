import OMAReductions.R_oeis_a305317_R1
import Mathlib

open OMA.S_oeis_a305317

namespace OMA.R_oeis_a305317_R1_H2_R1

/-- Product coordinates in the odd-maximum problem. The product
determines the ordered pair, and every product lies below m/2
except at the unit triple. -/
def H1 : Prop :=
  ∀ m x y : ℕ, x ≤ y → y ≤ m → IsMarkoffTriple x y m →
    x*y ≤ m ∧ (1 < m → 2*(x*y) ≤ m) ∧ x+y ≤ x*y+1 ∧
    (x+y)^2 + m^2 = (3*m+2)*(x*y) ∧
    (y-x)^2 + m^2 = (3*m-2)*(x*y) ∧
    ∀ u v, u ≤ v → IsMarkoffTriple u v m → u*v = x*y → u = x ∧ v = y

/-- Both adjacent odd moduli admit only prime factors congruent to
one modulo four. Their square roots in the product equations are units. -/
def H2 : Prop :=
  ∀ m N a : ℕ, m%2 ≠ 0 → (N = 3*m+2 ∨ N+2 = 3*m) →
    N ∣ a^2+m^2 → N.Coprime a ∧ ∀ r : ℕ, r.Prime → r ∣ N → r%4=1

/-- A collision factors the modulus and the increment. The two
cross divisibilities are independent of the maximum and involve
only the constant 16. -/
def H3 : Prop :=
  ∀ t m a u p q : ℕ, p < q → a+u < m → m%2 ≠ 0 → m.Coprime a →
    (m = 3*t+2 ∨ m+2 = 3*t) → a^2+t^2 = m*p → u^2+t^2 = m*q →
    ∃ k w i j : ℕ, 2 < k ∧ 2 < w ∧ k.Coprime w ∧ m = k*w ∧
      q-p = i*j ∧ k*i ≤ w*j ∧ w*j < m ∧
      k ∣ 9*(w*j)^2+16 ∧ w ∣ 9*(k*i)^2+16 ∧
      (k*i)^2 + (w*j)^2 + 4*t^2 = 2*m*(p+q)

/-- The remaining test uses common sum and difference indices for
two simultaneous divisor searches. It involves no Markoff triples. -/
def H4 : Prop :=
  ∀ m d s : ℕ, m%2 ≠ 0 → 0 < d → d < s → d+s ≤ m → Even (d+s) →
    let hit (N : ℕ) := (∀ r : ℕ, r.Prime → r ∣ N → r%4=1) ∧
      ∃ k w i j : ℕ, 2 < k ∧ 2 < w ∧ k.Coprime w ∧ N = k*w ∧
        d = i*j ∧ k*i ≤ w*j ∧ w*j < N ∧
        k ∣ 9*(w*j)^2+16 ∧ w ∣ 9*(k*i)^2+16 ∧
        (k*i)^2 + (w*j)^2 + 4*m^2 = 2*N*s
    ¬ (hit (3*m-2) ∧ hit (3*m+2))

theorem ordered_odd_input (m : ℕ) (hm : IsMarkoffNumber m) :
    ∃ x y, x ≤ y ∧ y ≤ m ∧ IsMarkoffTriple x y m := by
  have sort {m : ℕ} (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
      (h : IsMarkoffTriple a b m) : ∃ x y, x ≤ y ∧ y ≤ m ∧ IsMarkoffTriple x y m := by
    rcases le_total a b with l|l
    · exact ⟨a,b,l,hb,h⟩
    · exact ⟨b,a,l,ha,h.2.1,h.1,h.2.2.1,by linarith only [h.2.2.2]⟩
  obtain ⟨x,y,z,⟨hx,hy,hz,e⟩,rfl⟩ := hm
  by_cases xh : max y z ≤ x
  · rw [max_eq_left xh]
    exact sort y z (by omega) (by omega) ⟨hy,hz,hx,by linarith only [e]⟩
  · rw [max_eq_right (by omega : x ≤ max y z)]
    rcases le_total y z with l|l
    · rw [max_eq_right l]
      exact sort x y (by omega) l ⟨hx,hy,hz,e⟩
    · rw [max_eq_left l]
      exact sort x z (by omega) l ⟨hx,hz,hy,by linarith only [e]⟩

theorem excludeOddPair (code : H1) (prime : H2) (splitRoot : H3) (pair : H4)
    (m : ℕ) (hm : m%2 ≠ 0) (x y u v : ℕ)
    (l : x ≤ y) (r : y ≤ m) (h : IsMarkoffTriple x y m)
    (l' : u ≤ v) (r' : v ≤ m) (h' : IsMarkoffTriple u v m)
    (lt : x*y < u*v) : False := by
  obtain ⟨_,low,ab,ha,hb,_⟩ := code m x y l r h
  obtain ⟨bound,high,cd,hc,hd,_⟩ := code m u v l' r' h'
  let p := x*y
  let q := u*v
  have pos : 0 < x*y := Nat.mul_pos h.1 h.2.1
  have m1 : 1 < m := by omega
  have lo := low m1
  have hi := high m1
  let d := q-p
  let s := p+q
  have ds : d+s = 2*q := by unfold d s q p; omega
  have aux (N a b : ℕ) (ne : N = 3*m+2 ∨ N+2 = 3*m)
      (small : a+b < N) (f : a^2+m^2=N*p) (g : b^2+m^2=N*q) :
      (∀ r : ℕ, r.Prime → r ∣ N → r%4=1) ∧
      ∃ k w i j : ℕ, 2 < k ∧ 2 < w ∧ k.Coprime w ∧ N = k*w ∧
        d = i*j ∧ k*i ≤ w*j ∧ w*j < N ∧
        k ∣ 9*(w*j)^2+16 ∧ w ∣ 9*(k*i)^2+16 ∧
        (k*i)^2 + (w*j)^2 + 4*m^2 = 2*N*s := by
    obtain ⟨co,pr⟩ := prime m N a hm ne ⟨p,f⟩
    exact ⟨pr,splitRoot m N a b p q lt small (by omega) co ne f g⟩
  apply pair m d s hm (by unfold d q p; omega) (by unfold d s q p; omega)
    (by rw [ds]; exact hi) ⟨q,by omega⟩
  exact ⟨aux (3*m-2) (y-x) (v-u) (Or.inr (by omega)) (by omega) hb hd,
    aux (3*m+2) (x+y) (u+v) (Or.inl rfl) (by omega) ha hc⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a305317_R1.H2 := by
  intro code prime splitRoot pair m hm mark
  obtain ⟨x,y,l,r,h⟩ := ordered_odd_input m mark
  refine ⟨(x,y),⟨l,r,h⟩,?_⟩
  rintro ⟨u,v⟩ ⟨l',r',h'⟩
  rcases lt_trichotomy (u*v) (x*y) with e|e|e
  · exact (excludeOddPair code prime splitRoot pair m hm u v x y l' r' h' l r h e).elim
  · obtain ⟨rfl,rfl⟩ := (code m x y l r h).2.2.2.2.2 u v l' h' e
    rfl
  · exact (excludeOddPair code prime splitRoot pair m hm x y u v l r h l' r' h' e).elim

end OMA.R_oeis_a305317_R1_H2_R1

