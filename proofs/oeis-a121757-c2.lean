import OMAStatements.S_oeis_a121757_c2

open OMA.S_oeis_a121757_c2 OMA.S_oeis_a121757_c2.Dyck

namespace Ford

def Count {α : Type} (S : Set α) (v : ℚ) : Prop := S.Finite ∧ (S.ncard : ℚ) = v

theorem combine {α β γ : Type} {A : Set α} {B : Set β} {C : Set γ} {v w : ℚ}
    (ha : Count A v) (hb : Count B w) (f : α → γ) (g : β → γ)
    (hf : Set.InjOn f A) (hg : Set.InjOn g B)
    (hd : ∀ x ∈ A, ∀ y ∈ B, f x ≠ g y)
    (fa : ∀ x ∈ A, f x ∈ C) (gb : ∀ y ∈ B, g y ∈ C)
    (hc : ∀ z ∈ C, z ∈ f '' A ∪ g '' B) : Count C (v + w) := by
  have he : C = f '' A ∪ g '' B := by
    refine Set.Subset.antisymm hc ?_
    rintro _ (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
    · exact fa x hx
    · exact gb y hy
  have hd' : Disjoint (f '' A) (g '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    exact hd x hx y hy h.symm
  rw [he]
  refine ⟨(ha.1.image f).union (hb.1.image g), ?_⟩
  rw [Set.ncard_union_eq hd' (ha.1.image f) (hb.1.image g),
      hf.ncard_image, hg.ncard_image, Nat.cast_add, ha.2, hb.2]

-- 首个不可分段含有至少两对步的路径，用三个子路径表示。
def tall (n p r : ℕ) : Set (Dyck × Dyck × Dyck) :=
  {t | node (node t.1 t.2.1) t.2.2 ∈ paths n p r}

theorem decomp {n p r : ℕ} {v w : ℚ} (h : Count (paths n p r) v)
    (j : Count (tall (n+1) (p+1) (r+1)) w) :
    Count (paths (n+1) (p+1) (r+1)) (v+w) := by
  apply combine h j (node nil) (fun t => node (node t.1 t.2.1) t.2.2)
  · intro x _ y _ he
    exact (Dyck.node.inj he).2
  · rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ he
    simpa [and_assoc] using he
  · intros
    simp
  · intro x hx
    simp only [paths, Set.mem_ofPred_eq, semi, peaks, returns] at *
    omega
  · exact fun _ hy => hy
  · rintro (_ | ⟨(_ | ⟨a,b⟩),c⟩) hz
    · simp [paths, returns] at hz
    · left
      refine ⟨c, ?_, rfl⟩
      simp only [paths, Set.mem_ofPred_eq, semi, peaks, returns] at *
      omega
    · exact Or.inr ⟨(a,b,c), hz, rfl⟩

def wrap : Dyck → Dyck × Dyck × Dyck
  | nil => (nil,nil,nil)
  | node a c => (a,nil,c)

def rotate : Dyck × Dyck × Dyck → Dyck × Dyck × Dyck
  | (b,d,nil) => (nil,node b d,nil)
  | (b,d,node a c) => (a,node b d,c)

-- 把第一个内部不可分段移出外层。若内部只有一段，则直接去掉外层 UD。
theorem splitTall {n p r : ℕ} {v w : ℚ} (h : Count (paths n p (r+1)) v)
    (j : Count (tall (n+1) p (r+2)) w) :
    Count (tall (n+1) p (r+1)) (v+w) := by
  apply combine h j wrap rotate
  · rintro (_ | ⟨a,c⟩) hx (_ | ⟨b,d⟩) hy he <;>
      simp [wrap, paths, returns] at hx hy he ⊢
    exact he
  · rintro ⟨b,d,(_ | ⟨a,c⟩)⟩ hx ⟨f,g,(_ | ⟨e,i⟩)⟩ hy he <;>
      simp [rotate, tall, paths, returns] at hx hy he ⊢
    tauto
  · rintro (_ | ⟨a,c⟩) _ ⟨b,d,(_ | ⟨e,i⟩)⟩ _ <;> simp [wrap, rotate]
  · rintro (_ | ⟨a,c⟩) hx
    · simp [paths, returns] at hx
    simp only [wrap, tall, paths, Set.mem_ofPred_eq, semi, peaks, returns] at hx ⊢
    omega
  · rintro ⟨b,d,(_ | ⟨a,c⟩)⟩ hx
    · simp [tall, paths, returns] at hx
    simp only [rotate, tall, paths, Set.mem_ofPred_eq, semi, peaks, returns] at hx ⊢
    omega
  · rintro ⟨a,(_ | ⟨b,d⟩),c⟩ hz
    · left
      refine ⟨node a c, ?_, rfl⟩
      simp only [tall, paths, Set.mem_ofPred_eq, semi, peaks, returns] at hz ⊢
      omega
    · right
      refine ⟨(b,d,node a c), ?_, rfl⟩
      simp only [tall, paths, Set.mem_ofPred_eq, semi, peaks, returns] at hz ⊢
      omega

theorem bounds (w : Dyck) : returns w ≤ peaks w ∧ peaks w ≤ semi w := by
  induction w with
  | nil => simp [returns, peaks, semi]
  | node a b ha hb =>
    simp only [returns, peaks, semi]
    omega

theorem noTall (n p r : ℕ) (h : n ≤ p ∨ p < r) : Count (tall n p r) 0 := by
  have he : tall n p r = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨a,b,c⟩ hx
    have ha := bounds a
    have hb := bounds b
    have hc := bounds c
    simp only [tall, paths, Set.mem_ofPred_eq, semi, peaks, returns] at hx
    omega
  simp [Count, he]

theorem noReturn (n p : ℕ) (h : 0 < n) : Count (paths n p 0) 0 := by
  have he : paths n p 0 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro (_ | ⟨a,b⟩) hx <;> simp [paths, semi, returns, h.ne] at hx
  simp [Count, he]

theorem diagonal (r : ℕ) : Count (paths r r r) 1 := by
  induction r with
  | zero =>
    have he : paths 0 0 0 = {nil} := by
      ext w
      cases w <;> simp [paths, semi, returns, peaks]
    simp [Count, he]
  | succ r ih =>
    simpa using decomp ih (noTall _ _ _ (Or.inl le_rfl))

theorem offDiag (r k : ℕ) : Count (paths (r+k+1) (r+k+1) r) 0 := by
  induction r with
  | zero => exact noReturn _ _ (by omega)
  | succ r ih =>
    rw [show r.succ+k+1 = r+k+1+1 by omega]
    simpa using decomp ih (noTall _ _ _ (Or.inl le_rfl))

-- 参数化 r=s+1，p=r+k，n=p+t+1，使所有阶乘的下标非负。
def fac (n : ℕ) : ℚ := n.factorial

theorem fac_ne (n : ℕ) : fac n ≠ 0 := by
  unfold fac
  exact_mod_cast Nat.factorial_ne_zero n

theorem fac_zero : fac 0 = 1 := by simp [fac]
theorem fac_succ (n : ℕ) : fac (n+1) = (n+1 : ℚ) * fac n := by
  simp [fac, Nat.factorial_succ]

def f (s k t : ℕ) : ℚ :=
  (s+1 : ℚ) * fac (s+k+t+1) * fac (k+t) /
    (fac (s+k+1) * fac k * fac (t+1) * fac t)

def g (s k t : ℕ) : ℚ :=
  ((k : ℚ) + (s+1 : ℚ) * (t+1 : ℚ)) * fac (s+k+t) * fac (k+t) /
    (fac (s+k+1) * fac k * fac (t+1) * fac t)

theorem f_zero (k t : ℕ) : f 0 k t = g 0 k t := by
  simp only [f, g, Nat.cast_zero, zero_add, one_mul, fac_succ, Nat.cast_add]
  ring

theorem f_succ (s k t : ℕ) : f (s+1) k t = f s k t + g (s+1) k t := by
  simp only [f, g, Nat.add_right_comm s 1 k, Nat.add_right_comm (s+k) 1 t,
    fac_succ, Nat.cast_add, Nat.cast_one]
  field_simp (disch := first | apply fac_ne | positivity)
  ring

theorem g_base (s k : ℕ) : g s k 0 = 1 := by
  simp only [g, Nat.cast_zero, add_zero, fac_succ, fac_zero, Nat.cast_add]
  field_simp (disch := first | apply fac_ne | positivity)
  ring

theorem g_zero (s t : ℕ) : g s 0 (t+1) = f s 0 t := by
  simp only [g, f, Nat.cast_zero, zero_add, add_zero, ← Nat.add_assoc s t 1,
    fac_succ, fac_zero, Nat.cast_add, Nat.cast_one]
  field_simp (disch := first | apply fac_ne | positivity)

theorem g_succ (s k t : ℕ) :
    g s (k+1) (t+1) = f s (k+1) t + g (s+1) k (t+1) := by
  simp only [g, f, Nat.add_right_comm s 1 k, ← Nat.add_assoc,
    Nat.add_right_comm (s+k) 1 t, Nat.add_right_comm k 1 t,
    fac_succ, Nat.cast_add, Nat.cast_one]
  field_simp (disch := first | apply fac_ne | positivity)
  ring

def Layer (t : ℕ) : Prop := ∀ s k : ℕ,
  Count (paths (s+k+t+1+1) (s+k+1) (s+1)) (f s k t)

theorem layer_of_tall (t : ℕ) (ht : ∀ s k : ℕ,
    Count (tall (s+k+t+1+1) (s+k+1) (s+1)) (g s k t)) : Layer t := by
  intro s k
  induction s with
  | zero =>
    have h := decomp (noReturn (0+k+t+1) (0+k) (by omega)) (ht 0 k)
    rw [zero_add (g 0 k t), ← f_zero] at h
    exact h
  | succ s ih =>
    have hj := ht (s+1) k
    rw [show s+1+k = s+k+1 by omega, show s+k+1+t = s+k+t+1 by omega] at hj
    rw [show s.succ+k = s+k+1 by omega, show s+k+1+t = s+k+t+1 by omega, f_succ]
    exact decomp ih hj

-- 先按 n-p 归纳，再按 p-r 归纳求出第二类路径数，最后按 r 归纳。
theorem layers (t : ℕ) : Layer t := by
  induction t with
  | zero =>
    apply layer_of_tall
    intro s k
    rw [g_base]
    induction k generalizing s with
    | zero =>
      have hj := noTall (s+1+1) (s+1) (s+2) (Or.inr (by omega))
      simpa using splitTall (diagonal (s+1)) hj
    | succ k ih =>
      have hj := ih (s+1)
      rw [show s+1+k = s+k.succ by omega] at hj
      have hp : Count (paths (s+k.succ+1) (s+k.succ+1) (s+1)) 0 := by
        rw [show s+k.succ = s+1+k by omega]
        exact offDiag (s+1) k
      simpa using splitTall hp hj
  | succ t prev =>
    apply layer_of_tall
    intro s k
    induction k generalizing s with
    | zero =>
      rw [g_zero]
      have hj := noTall (s+t+1+1+1) (s+1) (s+2) (Or.inr (by omega))
      simpa [← Nat.add_assoc] using splitTall (prev s 0) hj
    | succ k ih =>
      have hj := ih (s+1)
      rw [show s+1+k = s+k.succ by omega] at hj
      rw [g_succ]
      exact splitTall (prev s k.succ) hj

theorem coeff (m s : ℕ) (h : s ≤ m) : D (m+1) (s+1) = a m s := by
  induction m generalizing s with
  | zero =>
    have hs : s = 0 := by omega
    simp [hs, D, a]
  | succ m ih =>
    cases s with
    | zero => simp [D, a]
    | succ s =>
      by_cases he : s = m
      · subst s
        simp [D, a]
      · rw [D, if_neg (by omega), if_neg (by omega), Nat.succ_sub_one,
          ih s (by omega), ih (s+1) (by omega)]
        unfold a
        rw [Nat.choose_succ_succ, Nat.factorial_succ (s+1)]
        ring

theorem desc_eq (m k d : ℕ) (h : m = k+d) :
    (m.descFactorial k : ℚ) = fac m / fac d := by
  rw [eq_div_iff (fac_ne d), mul_comm]
  have hv := Nat.factorial_mul_descFactorial (show k ≤ m by omega)
  rw [show m-k = d by omega] at hv
  unfold fac
  exact_mod_cast hv

theorem a_eq (s k : ℕ) :
    (a (s+k) s : ℚ) = (s+1 : ℚ) * fac (s+k) / fac k := by
  rw [eq_div_iff (fac_ne k)]
  have hv := Nat.choose_mul_factorial_mul_factorial (show s ≤ s+k by omega)
  rw [show s+k-s = k by omega] at hv
  unfold a fac
  rw [Nat.factorial_succ]
  push_cast
  have he : ((s+k).choose s : ℚ) * s.factorial * k.factorial = (s+k).factorial := by
    exact_mod_cast hv
  rw [← he]
  ring

theorem product (s k t : ℕ) :
    M (s+k+t+1+1) (s+k+1) * a (s+k) s * I (s+k+t+1+1) (s+k+1) (s+1) = f s k t := by
  unfold M I
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
    show s+k+t+1+1-(s+1)-1 = k+t by omega,
    show s+k+1-(s+1) = k by omega,
    desc_eq (s+k+t+1) (s+k) (t+1) (by omega),
    desc_eq (k+t) k t rfl, a_eq]
  change fac (s+k+t+1) / fac (t+1) / (fac (s+k) * fac (s+k+1)) *
    ((s+1 : ℚ) * fac (s+k) / fac k) * (fac (k+t) / fac t) = _
  unfold f
  field_simp (disch := apply fac_ne)

theorem edge (s k : ℕ) :
    (F (s+k+1) (s+k+1) (s+1) : ℚ) =
    M (s+k+1) (s+k+1) * a (s+k) s * I (s+k+1) (s+k+1) (s+1) := by
  cases k with
  | zero =>
    rw [show (F (s+0+1) (s+0+1) (s+1) : ℚ) = 1 from (diagonal (s+1)).2]
    simp only [M, a, I, Nat.add_zero, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_self,
      one_mul, Nat.descFactorial_zero, Nat.cast_one, mul_one, desc_eq s s 0 (by omega), fac_zero]
    change (1 : ℚ) = fac s / 1 / (fac s * fac (s+1)) * fac (s+1)
    field_simp (disch := apply fac_ne)
  | succ k =>
    have hv : (F (s+k.succ+1) (s+k.succ+1) (s+1) : ℚ) = 0 := by
      rw [show s+k.succ = s+1+k by omega]
      exact (offDiag (s+1) k).2
    have hi : I (s+k.succ+1) (s+k.succ+1) (s+1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hv, hi, Nat.cast_zero, mul_zero]

end Ford

open Ford

theorem OMA.solution : type_of% @OMA.S_oeis_a121757_c2.main := by
  intro n p r hr hp hn
  obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, p = s+k+1 := ⟨p-(s+1), by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, coeff (s+k) s (by omega)]
  refine ⟨rfl, ?_⟩
  by_cases he : n = s+k+1
  · subst n
    exact edge s k
  obtain ⟨t, rfl⟩ : ∃ t, n = s+k+t+1+1 := ⟨n-(s+k+2), by omega⟩
  rw [product]
  exact (layers t s k).2
