import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @SeokhunEom
-- H1 := ∀ c s p : ℕ → ℕ,     (∀ i < 2583, (p i).Prime ∧ p i % 12 = 1 ∧       ((c i = 25 ∧ s i = 31) ∨ (c i = 121 ∧ s i = 133) ∨ (c i = 289 ∧ s i = 307))) →     (∀ i, i+1 < 2583 → c (i+1)*p (i+1)+1 = s i*(p i+1)) → False

/-! A three-letter stretch of 2583 rows is impossible by modular translation on alternating pairs. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/963aad8589832858a3dd3d7156857536303e47b8/proofs/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @SeokhunEom
namespace SigmaAmble

def Core (a s : ℕ) : Prop :=
  (a = 25 ∧ s = 31) ∨ (a = 121 ∧ s = 133) ∨ (a = 289 ∧ s = 307)

lemma indivisible {p : ℕ} (h : p.Prime) (e : p%12 = 1)
    {m : ℕ} (a : 1 < m) (b : m%12 ≠ 1) : ¬ m ∣ p := by
  intro d
  rcases (Nat.dvd_prime h).mp d with z|z <;> omega

/- The forbidden words are 289 121 25 modulo 5, and 121 25 289 and 121 289 25 modulo 7. -/

lemma separated {a s p q : ℕ} (k : Core a s) (hp : p.Prime) (p₁ : p%12 = 1)
    (e : a*q+1 = s*(p+1)) : False := by
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact indivisible hp p₁ (m:=5) (by decide) (by decide) (by omega)
  · exact indivisible hp p₁ (m:=11) (by decide) (by decide) (by omega)
  exact indivisible hp p₁ (m:=17) (by decide) (by decide) (by omega)

lemma no_five {p q r : ℕ} (hp : p.Prime) (u : p%12 = 1)
    (v : 121*q+1 = 307*(p+1)) (w : 25*r+1 = 133*(q+1)) : False := by
  apply indivisible hp u (m:=5) (by decide) (by decide)
  have e : 5*(46*q+5*r) = p+5*(184*p+210) := by
    linarith only [v,w]
  exact (Nat.dvd_add_iff_left (dvd_mul_right 5 (184*p+210))).mpr
    (e ▸ dvd_mul_right 5 (46*q+5*r))

lemma no_seven {a s p q r t : ℕ} (k : Core a s) (ht : t.Prime) (t₁ : t%12 = 1)
    (d : (25*q+1 = 133*(p+1) ∧ 289*r+1 = 31*(q+1) ∧ a*t+1 = 307*(r+1)) ∨
         (289*q+1 = 133*(p+1) ∧ 25*r+1 = 307*(q+1) ∧ a*t+1 = 31*(r+1))) : False := by
  have j : 7 ∣ a*t := by omega
  rcases (show Nat.Prime 7 by decide).dvd_mul.mp j with u|u
  · unfold Core at k
    omega
  exact indivisible ht t₁ (by decide) (by decide) u

def tier (a b : ℕ) : ℕ :=
  if a = 121 ∨ b = 121 then (if a = 289 ∨ b = 289 then 2 else 1) else 0

lemma tier_le (a b : ℕ) : tier a b ≤ 2 := by unfold tier; split_ifs <;> decide

set_option maxHeartbeats 1200000 in
lemma order {a b d z s t w l x y u v : ℕ}
    (A : Core a s) (B : Core b t) (C : Core d w) (Z : Core z l)
    (p : x.Prime) (q : y.Prime) (r : v.Prime) (p₁ : x%12 = 1) (q₁ : y%12 = 1)
    (r₁ : v%12 = 1) (e : b*y+1 = s*(x+1)) (f : d*u+1 = t*(y+1))
    (g : z*v+1 = w*(u+1)) : tier a b ≤ tier b d ∧ (tier a b = tier b d → a = d) := by
  have h : a ≠ b := fun j => separated A p p₁ (j.symm ▸ e)
  have i : b ≠ d := fun j => separated B q q₁ (j.symm ▸ f)
  rcases A with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases C with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | contradiction | decide | skip
  · exact (no_seven Z r r₁ (.inl ⟨e,f,g⟩)).elim
  · exact (no_seven Z r r₁ (.inr ⟨e,f,g⟩)).elim
  exact (no_five p p₁ e f).elim

end SigmaAmble

namespace SigmaSwiftlet
open SigmaAmble

/- For each ordered pair choose a modulus in which two steps act as a translation. -/

/- Writing the two equations as b*y+1 = s*(x+1), a*z+1 = t*(y+1)
gives A*z = B*x + G with A = a*b, B = s*t and G = t*(s-1) + b*(t-1).
Choose m dividing B-A and w with w*G congruent to A modulo m. -/
lemma translate {A B G m w x z : ℕ} (h : A*z = B*x+G)
    (hg : 0 < G) (hs : A < B) (hc : m.Coprime A)
    (u : B ≡ A [MOD m]) (v : w*G ≡ A [MOD m]) :
    x < z ∧ w*z ≡ w*x+1 [MOD m] := by
  constructor
  · by_contra! e
    have := Nat.mul_le_mul hs.le e
    omega
  apply Nat.ModEq.cancel_left_of_coprime hc
  calc
    A * (w*z) = B * (w*x) + w*G := by
      rw [mul_left_comm A w z, h]
      ring
    _ ≡ A * (w*x) + A [MOD m] := (u.mul_right _).add v
    _ = A * (w*x+1) := by ring

def span (t : ℕ) := if t = 0 then 191 else if t = 1 then 122 else 977

lemma certificate {a b s t : ℕ} (ha : Core a s) (hb : Core b t) (e : a ≠ b) :
    ∃ m w : ℕ, 1 < m ∧ m ≤ span (tier a b) ∧ (m%12 = 1 → 2*m ≤ span (tier a b)) ∧ m.Coprime w ∧
      ∀ x y z : ℕ, b*y+1 = s*(x+1) → a*z+1 = t*(y+1) →
        x < z ∧ w*z ≡ w*x+1 [MOD m] := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> try contradiction
  · refine ⟨61, 39, by decide, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=3025) (B:=4123) (G:=19962) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨191, 17, by decide, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=7225) (B:=9517) (G:=97644) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨61, 44, by decide, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=3025) (B:=4123) (G:=4842) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨977, 848, by decide, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=34969) (B:=40831) (G:=128958) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨191, 140, by decide, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=7225) (B:=9517) (G:=10236) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨977, 682, by decide, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=34969) (B:=40831) (G:=56670) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)

lemma cycle (P : ℕ → ℕ) {m w k : ℕ} (h : 1 < m) (a : m ≤ k) (b : m%12 = 1 → 2*m ≤ k) (c : m.Coprime w)
    (p : ∀ i, i ≤ k → (P i).Prime ∧ P i%12 = 1)
    (e : ∀ i, i < k → P i < P (i+1) ∧ w*P (i+1) ≡ w*P i+1 [MOD m]) : False := by
  have shift : ∀ i, i ≤ k → w*P i ≡ w*P 0+i [MOD m] := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.ModEq.refl _
    | succ i ih =>
      intro u
      exact (e i u).2.trans ((ih (by omega)).add_right 1)
  have hit (i) (u : i ≤ k) (v : w*P 0+i ≡ 0 [MOD m]) : m = P i := by
    have d : m ∣ P i := c.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp ((shift i u).trans v))
    exact ((Nat.dvd_prime (p i u).1).mp d).resolve_left (by omega)
  let j := m - (w*P 0)%m
  have z : j ≤ m := Nat.sub_le _ _
  have v : w*P 0+j ≡ 0 [MOD m] := by
    apply ((Nat.mod_modEq (w*P 0) m).symm.add_right j).trans
    rw [Nat.add_sub_of_le (Nat.mod_lt _ (show 0 < m by omega)).le]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have e₀ : m = P j := hit j (by omega) v
  have t := b (e₀.symm ▸ (p j (by omega)).2)
  have v' : w*P 0+(j+m) ≡ 0 [MOD m] := by
    rw [← add_assoc]
    exact v.add (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have gt : ∀ n, j < n → n ≤ k → P j < P n := by
    intro n l
    induction n, l using Nat.le_induction with
    | base => exact fun u => (e j u).1
    | succ n _ ih => exact fun u => lt_trans (ih (by omega)) (e n u).1
  exact (gt (j+m) (by omega) (by omega)).ne
    (e₀.symm.trans (hit _ (by omega) v'))

variable {c s p : ℕ → ℕ} {L i j k t : ℕ}

structure Strip (L : ℕ) (c s p : ℕ → ℕ) : Prop where
  data : ∀ i<L, (p i).Prime ∧ p i % 12 = 1 ∧ Core (c i) (s i)
  step : ∀ i, i+1<L → c (i+1)*p (i+1)+1 = s i*(p i+1)

def rank (c : ℕ → ℕ) (i : ℕ) := tier (c i) (c (i+1))

lemma Strip.rise (h : Strip L c s p) (b : i+3<L) :
    rank c i ≤ rank c (i+1) ∧ (rank c i = rank c (i+1) → c i = c (i+2)) := by
  obtain ⟨x,u,a⟩ := h.data i (by omega)
  obtain ⟨y,v,d⟩ := h.data (i+1) (by omega)
  obtain ⟨z,w,g⟩ := h.data (i+3) b
  exact SigmaAmble.order a d (h.data (i+2) (by omega)).2.2 g x y z u v w
    (h.step i (by omega)) (h.step (i+1) (by omega)) (h.step (i+2) b)

lemma Strip.mono (h : Strip L c s p) (a : i ≤ j) (b : j+2<L) :
    rank c i ≤ rank c j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.rise b).1

lemma Strip.period (h : Strip L c s p) (b : j+k+2<L) (e : rank c j = rank c (j+k)) :
    ∀ r, r < k → c (j+r) = c (j+r+2) := by
  intro r v
  have a := h.rise (by omega : j+r+3<L)
  exact a.2 (le_antisymm a.1
    ((h.mono (by omega : j+r+1 ≤ j+k) b).trans
      (e ▸ h.mono (by omega : j ≤ j+r) (by omega) : rank c (j+k) ≤ rank c (j+r))))

lemma Strip.unique (h : Strip L c s p) (a : i<L) (b : j<L) (z : c i=c j) :
    s i=s j := by
  have u := (h.data _ a).2.2
  have v := (h.data _ b).2.2
  unfold Core at u v
  omega

lemma Strip.progress (h : Strip L c s p) (a : t ≤ rank c j) (v₀ : span t = k)
    (d : j+2*k+2<L) : t < rank c (j+2*k) := by
  by_contra! i
  have w := h.mono (Nat.le_add_right j (2*k)) d
  have o : rank c j = rank c (j+2*k) := by omega
  have rep := h.period d o
  obtain ⟨r₀,f,a₀⟩ := h.data j (by omega)
  have b := (h.data (j+1) (by omega)).2.2
  have ne : c j ≠ c (j+1) := by
    intro z
    have e := h.step j (by omega)
    rw [← z] at e
    exact separated a₀ r₀ f e
  obtain ⟨m,w₀,r,u,w₁,v,g⟩ := SigmaSwiftlet.certificate a₀ b ne
  change m ≤ span (rank c j) at u
  change m%12 = 1 → 2*m ≤ span (rank c j) at w₁
  rw [show rank c j=t by omega,v₀] at u w₁
  have parity : ∀ t e, e ≤ 1 → t ≤ k → c (j+2*t+e) = c (j+e) := by
    intro t e z
    induction t with
    | zero => simp
    | succ t ih =>
      intro t₁
      rw [show j+2*(t+1)+e = j+(2*t+e)+2 by omega, ← rep _ (by omega), ← add_assoc]
      exact ih (by omega)
  apply SigmaSwiftlet.cycle (fun t => p (j+2*t)) r u w₁ v
  · intro i hi
    have d := h.data (j+2*i) (by omega)
    exact ⟨d.1,d.2.1⟩
  intro i hi
  have e := h.step (j+2*i) (by omega)
  have f := h.step (j+2*i+1) (by omega)
  have x : c (j+2*i) = c j := parity i 0 (by omega) (by omega)
  have y := parity i 1 (by omega) (by omega)
  have z : c (j+2*(i+1)) = c j := parity (i+1) 0 (by omega) (by omega)
  have eq : s (j+2*i) = s j := h.unique (by omega) (by omega) x
  have eq' : s (j+2*i+1) = s (j+1) := h.unique (by omega) (by omega) y
  rw [eq,y] at e
  rw [show j+2*i+1+1 = j+2*(i+1) by omega, eq', z] at f
  exact g _ _ _ e f

theorem bound (h : Strip 2583 c s p) : False := by
  have a : 0 < rank c 382 := h.progress (j:=0) (Nat.zero_le _) (k:=191) rfl (by decide)
  have b : 1 < rank c 626 := h.progress (j:=382) (t:=1) a (k:=122) rfl (by decide)
  have d : 2 < rank c 2580 := h.progress (j:=626) (t:=2) b (k:=977) rfl (by decide)
  exact d.not_ge (tier_le _ _)

end SigmaSwiftlet

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c s p v e
  exact SigmaSwiftlet.bound (c:=c) (s:=s) (p:=p) ⟨v,e⟩
