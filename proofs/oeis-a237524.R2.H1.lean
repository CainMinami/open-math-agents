import OMAReductions.R_oeis_a237524_R2
import Mathlib

namespace BinaryParts

def Pack (d budget : ℕ) : Prop :=
  ∃ (s : ℕ) (l : List ℕ), s ≤ budget ∧ l.length ≤ s ∧
    (0 < d → l.length < s) ∧ (∀ x ∈ l, 0 < x) ∧
    l.sum = l.length + s + d ∧ l.prod = 2^s

theorem merge {d e u v : ℕ} (h : Pack d u) (g : Pack e v) :
    Pack (d+e) (u+v) := by
  obtain ⟨s,a,hs,ha,pa,oa,sa,ma⟩ := h
  obtain ⟨t,b,ht,hb,pb,ob,sb,mb⟩ := g
  refine ⟨s+t,a++b,by omega,by rw [List.length_append]; omega,
    ?_,?_,?_,?_⟩
  · rw [List.length_append]
    omega
  · intro x hx
    exact (List.mem_append.mp hx).elim (oa x) (ob x)
  · rw [List.sum_append,List.length_append,sa,sb]
    omega
  · rw [List.prod_append,ma,mb,pow_add]

theorem relax {d u v : ℕ} (h : Pack d u) (le : u ≤ v) : Pack d v := by
  obtain ⟨s,l,hs,rest⟩ := h
  exact ⟨s,l,hs.trans le,rest⟩

theorem bit (i : ℕ) : Pack (2^i) (3*i+2) := by
  by_cases z : i = 0
  · subst i
    exact ⟨2,[4],by decide⟩
  refine ⟨i+2*(i+1),2^i :: List.replicate (i+1) 4,by omega,?_,?_,?_,?_,?_⟩
  · simp only [List.length_cons,List.length_replicate]
    omega
  · simp only [List.length_cons,List.length_replicate]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · positivity
    · have := (List.mem_replicate.mp h).2
      omega
  · simp only [List.sum_cons,List.sum_replicate,smul_eq_mul,List.length_cons,
      List.length_replicate]
    omega
  · rw [List.prod_cons,List.prod_replicate,pow_add 2 i,pow_mul 2]
    rfl

theorem binary (b d : ℕ) (h : d < 2^b) : Pack d (2*b^2) := by
  induction b generalizing d with
  | zero =>
    have hd : d = 0 := by simpa using h
    subst d
    exact ⟨0,[],by decide⟩
  | succ b ih =>
    rw [pow_succ] at h
    by_cases low : d < 2^b
    · exact relax (ih d low) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
    · have a := merge (ih (d-2^b) (by omega)) (bit b)
      rw [Nat.sub_add_cancel (by omega)] at a
      exact relax a (by nlinarith)

theorem padded {k d : ℕ} (hd : 0 < d) (pack : Pack d (k+1)) :
    ∃ l : List ℕ, l.length = k ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = 2*k+1+d ∧ l.prod = 2^(k+1) := by
  obtain ⟨s,l,le,_,len,pos,sum,prod⟩ := pack
  have := len hd
  refine ⟨l ++ List.replicate (k+1-s) 2 ++ List.replicate (s-l.length-1) 1,?_,?_,?_,?_⟩
  · simp only [List.length_append,List.length_replicate]
    omega
  · intro x hx
    simp only [List.mem_append,List.mem_replicate] at hx
    rcases hx with (h|h)|h
    · exact pos x h
    · omega
    · omega
  · simp only [List.sum_append,List.sum_replicate,smul_eq_mul,mul_one,sum]
    omega
  · rw [List.prod_append,List.prod_append,prod,List.prod_replicate,List.prod_replicate,
       one_pow,mul_one,← pow_add, Nat.add_sub_of_le le]



/-- Split a power of two into h powers. At fixed h and a, every d
in this interval increments the product exponent by exactly d. -/
theorem split_block (h a d : ℕ) (hh : 1 ≤ h) (ha : h ≤ a)
    (hd : 4*d ≤ (h-2)^2) :
    ∃ v : ℕ, 1 ≤ v ∧ 2*v+h*(h+1) = 2*h*a + 2 + 2*d ∧
    ∃ l : List ℕ, l.length = h ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = 2^a ∧ l.prod = 2^v := by
  induction h using Nat.strong_induction_on generalizing a d with
  | h h ih =>
    match h with
    | 0 => omega
    | 1 =>
      norm_num at hd
      exact ⟨a,ha,by omega,[2^a],by simp [show 0 < (2:ℕ)^a by positivity]⟩
    | 2 =>
      norm_num at hd
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      refine ⟨u+u,by omega,by omega,[2^u,2^u],rfl,?_,?_,?_⟩
      · simp [show 0 < (2:ℕ)^u by positivity]
      · simp [pow_succ, Nat.mul_two]
      · simp [pow_add]
    | m+3 =>
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      change 4*d ≤ (m+1)^2 at hd
      by_cases small : 4*d ≤ m^2
      · obtain ⟨v,hv,e,l,len,pos,sum,prod⟩ :=
          ih (m+2) (by omega) u d (by omega) (by omega) small
        refine ⟨v+u,by omega,by nlinarith [e],2^u :: l,?_,?_,?_,?_⟩
        · rw [List.length_cons,len]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · positivity
          · exact pos x hx
        · rw [List.sum_cons,sum,pow_succ,Nat.mul_two]
        · rw [List.prod_cons,prod,pow_add,mul_comm]
      · have hm : 0 < m := by
          by_contra! z
          have hm0 : m = 0 := by omega
          rw [hm0] at small hd
          norm_num at small hd
          omega
        have dm : m ≤ d := by
          have haux : 4*m ≤ m^2+4 := by nlinarith [sq_nonneg ((m:ℤ)-2)]
          omega
        have new : 4*(d-m) ≤ (m+1-2)^2 := by
          rw [show m+1-2=m-1 by omega]
          have eq : m-1+1=m := by omega
          have rel : (m+1)^2 = (m-1)^2 + 4*m := by nlinarith
          omega
        obtain ⟨v,hv,e,l,len,pos,sum,prod⟩ :=
          ih (m+1) (by omega) u (d-m) (by omega) (by omega) new
        obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
        refine ⟨w+(w+v),by omega,?_,2^w :: 2^w :: l,?_,?_,?_,?_⟩
        · have ee : d-m+m=d := by omega
          nlinarith
        · rw [List.length_cons,List.length_cons,len]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl|rfl|hx
          · positivity
          · positivity
          · exact pos x hx
        · rw [List.sum_cons,List.sum_cons,sum,pow_succ _ (w+1),pow_succ _ w]
          ring
        · rw [List.prod_cons,List.prod_cons,prod,pow_add,pow_add]


theorem adjust (h a k u : ℕ) (hh : 1 ≤ h) (ha : h ≤ a)
    (hk : 0 < k) (room : 4*(k-1) ≤ (h-2)^2) :
    ∃ v : ℕ, 1 ≤ v ∧ k ∣ u+(v-1) ∧
    ∃ l : List ℕ, l.length = h ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = 2^a ∧ l.prod = 2^v := by
  obtain ⟨v,hv,e,_⟩ := split_block h a 0 hh ha (by simp)
  let z := u+(v-1)
  let d := (k-z%k)%k
  have hd : d < k := Nat.mod_lt _ hk
  have rem : k ∣ z+d := by
    have hz := Nat.mod_add_div z k
    have ht := Nat.mod_lt z hk
    by_cases zero : z%k = 0
    · have zd : d = 0 := by simp [d,zero]
      rw [zd,add_zero]
      exact Nat.dvd_of_mod_eq_zero zero
    · have dd : d = k-z%k := Nat.mod_eq_of_lt (by omega)
      exact ⟨z/k+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  obtain ⟨w,hw,ew,hwit⟩ := split_block h a d hh ha (by omega)
  have target : z+d = u+(w-1) := by dsimp [z]; omega
  exact ⟨w,hw,by rwa [← target],hwit⟩

theorem phi_shift (P t : ℕ) :
    Nat.totient (P * 2^(t+1)) = 2^t * Nat.totient (2*P) := by
  induction t with
  | zero => simp [mul_comm]
  | succ t ih =>
    have ev : Even (P*2^(t+1)) := even_iff_two_dvd.mpr
      (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _)
    rw [show P*2^(t+1+1) = 2*(P*2^(t+1)) by rw [pow_succ _ (t+1)]; ring,
        Nat.totient_two_mul_of_even ev, ih,pow_succ]
    ring


theorem scale_values (c : ℕ) (l : List ℕ) :
    (l.map (c*·)).sum = c*l.sum ∧ (l.map (c*·)).prod = c^l.length*l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,ih.1,ih.2,
      pow_succ]
    constructor <;> ring

end BinaryParts

open BinaryParts

theorem OMA.solution : OMA.R_oeis_a237524_R2.H1 := by
  intro k n hk hn cov
  rcases cov with ⟨b,hb,le⟩|⟨l,h,a,c,u,t,len,pos,hh,ha,room,hc,sum,tot⟩
  · have pack := relax (binary b _ hb) le
    obtain ⟨l,len,pos,sum,prod⟩ := padded (by omega) pack
    refine ⟨l,len,pos,by omega,2,?_⟩
    rw [prod,Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  · obtain ⟨v,hv,dv,s,hs,ps,ss,pr⟩ := adjust h a k u hh ha (by omega) room
    obtain ⟨w,ew⟩ := dv
    refine ⟨l++s.map (c*·),?_,?_,?_,t*2^w,?_⟩
    · simpa [hs] using len
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact pos x h
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact Nat.mul_pos hc (ps y hy)
    · rw [List.sum_append,(scale_values c s).1,ss,sum]
    · rw [List.prod_append,(scale_values c s).2,hs,pr,← Nat.mul_assoc,
          show (2:ℕ)^v = 2^(v-1+1) by rw [Nat.sub_add_cancel hv],
          phi_shift,tot, mul_pow, ← pow_mul, mul_comm w k,← ew,pow_add]
      ring
