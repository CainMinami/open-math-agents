import OMAStatements.S_oeis_a328982

namespace Greedy
-- Credit: @julianibarz
open OMA.S_oeis_a328982

def eps (m : ℕ) : ℕ := m.factorization 2 % 2

theorem eps_bound (m : ℕ) : eps m < 2 := Nat.mod_lt _ (by omega)

theorem eps_zero : eps 0 = 0 := by simp [eps]

theorem eps_odd (m : ℕ) : eps (2*m+1) = 0 := by
  have h : ¬ 2 ∣ 2*m+1 := by omega
  simp [eps, Nat.factorization_eq_zero_of_not_dvd h]

theorem eps_double (m : ℕ) (hm : 0 < m) : eps (2*m) + eps m = 1 := by
  have h : (2*m).factorization 2 = 1 + m.factorization 2 := by
    rw [Nat.factorization_mul (by omega) (by omega : m ≠ 0)]
    simp [Nat.prime_two.factorization]
  unfold eps
  rw [h]
  omega

def seq (i : ℕ) : ℕ :=
  let m := i / 4
  if i % 4 = 0 then 10*m+1+eps m
  else if i % 4 = 1 then 5*m+3
  else if i % 4 = 2 then 10*m+7
  else 5*(m+1)

theorem seq0 (m : ℕ) : seq (4*m) = 10*m+1+eps m := by
  simp [seq, show 4*m/4 = m by omega]

theorem seq1 (m : ℕ) : seq (4*m+1) = 5*m+3 := by
  simp [seq, show (4*m+1)/4 = m by omega, show (4*m+1)%4 = 1 by omega]

theorem seq2 (m : ℕ) : seq (4*m+2) = 10*m+7 := by
  simp [seq, show (4*m+2)/4 = m by omega, show (4*m+2)%4 = 2 by omega]

theorem seq3 (m : ℕ) : seq (4*m+3) = 5*(m+1) := by
  simp [seq, show (4*m+3)/4 = m by omega, show (4*m+3)%4 = 3 by omega]

theorem seq_zero : seq 0 = 1 := by simpa [eps_zero] using seq0 0

theorem diff0 (m : ℕ) : difference seq (4*m) = 2-5*(m:ℤ)-eps m := by
  simp only [difference,seq0,seq1]
  omega

theorem diff1 (m : ℕ) : difference seq (4*m+1) = (5 : ℤ)*m+4 := by
  have h : 4*m+1+1 = 4*m+2 := by omega
  simp only [difference, h, seq1, seq2]
  omega

theorem diff2 (m : ℕ) : difference seq (4*m+2) = -((5 : ℤ)*m+2) := by
  have h : 4*m+2+1 = 4*m+3 := by omega
  simp only [difference, h, seq2, seq3]
  omega

theorem diff3 (m : ℕ) :
    difference seq (4*m+3) = (5 : ℤ)*(m+1)+1+eps (m+1) := by
  have h : 4*m+3+1 = 4*(m+1) := by omega
  simp only [difference, h, seq3, seq0]
  omega

lemma four (i : ℕ) : ∃ m, i=4*m ∨ i=4*m+1 ∨ i=4*m+2 ∨ i=4*m+3 :=
  ⟨i/4,by omega⟩

-- The high terms and the positive differences fall in complementary
-- residue classes. At even indices this uses the flip of eps on doubling.
theorem high0_ne_up3 (m q : ℕ) (hq : 0 < q) :
    10*m+1+eps m ≠ 5*q+1+eps q := by
  intro h
  have hm := eps_bound m
  have hq' := eps_bound q
  have he : q = 2*m := by omega
  subst q
  have hf := eps_double m (by omega)
  omega

theorem high2_ne_up3 (m q : ℕ) : 10*m+7 ≠ 5*q+1+eps q := by
  intro h
  have hq := eps_bound q
  have he : q = 2*m+1 := by omega
  subst q
  have hf := eps_odd m
  omega

lemma sep (i j : ℕ) : (seq i=seq j → i=j) ∧
    (difference seq i=difference seq j → i=j) ∧ (seq i:ℤ)≠difference seq j := by
  obtain ⟨m,hi⟩ := four i
  obtain ⟨n,hj⟩ := four j
  have h := eps_bound m
  have h' := eps_bound n
  have g := eps_bound (m+1)
  have g' := eps_bound (n+1)
  have a := high0_ne_up3 m (n+1) (by omega)
  have b := high2_ne_up3 m (n+1)
  have z : m≠0 ∨ eps m=0 := by by_cases t : m=0 <;> simp [t,eps_zero]
  have z' : n≠0 ∨ eps n=0 := by by_cases t : n=0 <;> simp [t,eps_zero]
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    simp only [seq0,seq1,seq2,seq3,diff0,diff1,diff2,diff3] <;> omega

lemma valid : admissible seq :=
  ⟨fun i => by dsimp [seq]; split_ifs <;> omega,fun i j => (sep i j).1,
    fun i j => (sep i j).2.1,fun i j => (sep i j).2.2⟩

lemma negative (k : ℕ) : occursInA328982 k ↔ ∃ i, difference seq i = -(k:ℤ) := by
  unfold occursInA328982
  change _ ∨ (∃ m, 1≤m ∧ k=5*m-2+eps m) ↔ _
  constructor
  · rintro (⟨m,rfl⟩|⟨m,hm,rfl⟩)
    · exact ⟨4*m+2,by rw [diff2]; omega⟩
    exact ⟨4*m,by rw [diff0]; omega⟩
  rintro ⟨i,h⟩
  obtain ⟨m,rfl|rfl|rfl|rfl⟩ := four i <;>
    simp only [diff0,diff1,diff2,diff3] at h <;> try omega
  · have := eps_bound m
    exact Or.inr ⟨m,by omega,by omega⟩
  exact Or.inl ⟨m,by omega⟩

-- A value is occupied after reading through the term of index i.
def occupied (i x : ℕ) : Prop :=
  (∃ j, j ≤ i ∧ seq j = x) ∨ (∃ j, j < i ∧ difference seq j = (x : ℤ))

theorem occupied_mono {i j x : ℕ} (h : i ≤ j) (hx : occupied i x) :
    occupied j x := by
  rcases hx with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
  · exact Or.inl ⟨k, by omega, he⟩
  · exact Or.inr ⟨k, by omega, he⟩

theorem early_high (q : ℕ) (hq : 0 < q) :
    occupied (4*q-1) (5*q+2-eps q) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, q = 2*m ∨ q = 2*m+1 :=
    ⟨q/2, by omega⟩
  · have he := eps_double m (by omega)
    exact Or.inl ⟨4*m, by omega, by rw [seq0]; omega⟩
  · have he := eps_odd m
    exact Or.inl ⟨4*m+2, by omega, by rw [seq2, he]; omega⟩

-- After the first step, all positive values through i + floor(i/4) + 2
-- have been used, either as a term or as a first difference.
lemma used {i x : ℕ} (hi : 0<i) (hp : 0<x) (h : x ≤ i+i/4+2) : occupied i x := by
  obtain ⟨q,l,u⟩ : ∃ q,5*q ≤ x ∧ x < 5*q+5 := ⟨x/5,by omega,by omega⟩
  by_cases a : x=5*q+4
  · exact Or.inr ⟨4*q+1,by omega,by rw [diff1]; omega⟩
  by_cases b : x=5*q+3
  · exact Or.inl ⟨4*q+1,by omega,(seq1 q).trans b.symm⟩
  by_cases z : q=0
  · rcases (show x=1 ∨ x=2 by omega) with rfl|rfl
    · exact Or.inl ⟨0,by omega,seq_zero⟩
    exact Or.inr ⟨0,hi,by simpa [eps_zero] using diff0 0⟩
  by_cases e : x=5*q+2-eps q
  · rw [e]
    exact occupied_mono (by omega) (early_high q (by omega))
  have := eps_bound q
  obtain ⟨m,rfl⟩ : ∃ m,q=m+1 := ⟨q-1,by omega⟩
  by_cases c : x=5*(m+1)
  · exact Or.inl ⟨4*m+3,by omega,(seq3 m).trans c.symm⟩
  exact Or.inr ⟨4*m+3,by omega,by rw [diff3]; omega⟩

lemma smaller_blocked (i x : ℕ) (hx : 0 < x) (hlt : x < seq (i+1)) :
    occupied i x ∨ (seq i ≤ x ∧ occupied i (x-seq i)) := by
  by_cases hi : i=0
  · subst i
    rw [show seq (0+1)=3 from seq1 0] at hlt
    have t : occupied 0 1 := Or.inl ⟨0,le_rfl,seq_zero⟩
    rw [seq_zero]
    rcases (show x=1 ∨ x=2 by omega) with rfl|rfl
    · exact Or.inl t
    exact Or.inr ⟨by decide,t⟩
  by_cases b : x ≤ i+i/4+2
  · exact Or.inl (used (by omega) hx b)
  obtain ⟨m,rfl|rfl|rfl|rfl⟩ := four i
  · rw [seq1] at hlt; omega
  · have h : seq (4*m+1+1)=10*m+7 := seq2 m
    rw [seq1]
    exact Or.inr ⟨by omega,used (by omega) (by omega) (by omega)⟩
  · have h : seq (4*m+2+1)=5*(m+1) := seq3 m
    omega
  have h : seq (4*m+3+1)=10*(m+1)+1+eps (m+1) := by
    rw [show 4*m+3+1=4*(m+1) by omega,seq0]
  rw [seq3]
  refine Or.inr ⟨by omega,?_⟩
  by_cases hd : x-5*(m+1) ≤ 5*(m+1)
  · exact used (by omega) (by omega) (by omega)
  have := eps_bound (m+1)
  rw [show x-5*(m+1)=5*(m+1)+2-eps (m+1) by omega]
  exact occupied_mono (by omega) (early_high (m+1) (by omega))

theorem blocked_for_admissible {t : ℕ → ℕ} (ht : admissible t) (i : ℕ)
    (hprev : ∀ j, j ≤ i → t j = seq j) :
    ¬ t (i+1) < seq (i+1) := by
  intro hlt
  obtain ⟨hpos, hinj, hdiff, hdisj⟩ := ht
  have hprevDiff (j : ℕ) (hj : j < i) : difference t j = difference seq j := by
    simp only [difference, hprev j (by omega), hprev (j+1) (by omega)]
  rcases smaller_blocked i (t (i+1)) (hpos _) hlt with h | ⟨hle,h⟩
  · rcases h with ⟨j,hj,hval⟩ | ⟨j,hj,hval⟩
    · have he : t j = t (i+1) := (hprev j hj).trans hval
      have hidx := hinj he
      omega
    · exact hdisj (i+1) j ((hprevDiff j hj).trans hval).symm
  · have hd : difference t i = ((t (i+1)-seq i : ℕ) : ℤ) := by
      unfold difference
      rw [hprev i le_rfl]
      omega
    rcases h with ⟨j,hj,hval⟩ | ⟨j,hj,hval⟩
    · have he : t j = t (i+1)-seq i := (hprev j hj).trans hval
      apply hdisj j i
      rw [he, hd]
    · have he := hdiff ((hprevDiff j hj).trans (hval.trans hd.symm))
      omega

theorem seq_le_of_prefix {t : ℕ → ℕ} (ht : admissible t) (i : ℕ)
    (hprev : ∀ j, j < i → t j = seq j) : seq i ≤ t i := by
  cases i with
  | zero =>
    rw [seq_zero]
    exact ht.1 0
  | succ i =>
    exact le_of_not_gt (blocked_for_admissible ht i (fun j hj => hprev j (by omega)))

theorem seq_least (t : ℕ → ℕ) (ht : admissible t) :
    t = seq ∨ Pi.Lex (· < ·) (· < ·) seq t := by
  classical
  by_cases h : t = seq
  · exact Or.inl h
  have hex : ∃ i, t i ≠ seq i := Function.ne_iff.mp h
  let i := Nat.find hex
  have hprev (j : ℕ) (hj : j<i) : t j=seq j := not_not.mp (Nat.find_min hex hj)
  exact Or.inr ⟨i,fun j hj => (hprev j hj).symm,
    lt_of_le_of_ne (seq_le_of_prefix ht i hprev) (Nat.find_spec hex).symm⟩
end Greedy

open Greedy
theorem OMA.solution : type_of% @OMA.S_oeis_a328982.main :=
  ⟨seq,valid,seq_least,negative⟩
