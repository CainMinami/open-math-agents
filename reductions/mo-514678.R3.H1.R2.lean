import OMAReductions.R_mo_514678_R3

-- Reduction mo-514678.R3.H1.R2 of step mo-514678.R3.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_mo_514678_R3_H1_R2

-- Source: https://mathoverflow.net/questions/514678
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/327127
-- Credit: @Qwert-ly for the original rows and residue conditions.
-- Source: reductions/mo-514678.R3.H1.R1.lean
-- Credit: @GTXFerrari for the finite range H1 reproduced below.

/-!
Write t = 3b at the cut immediately before the remaining path. The
ordinary rows stop at the incoming pair (3b+1,3b+2), leaving m+3b
places. The parent allows this remainder to be as long as 7m/4.

A new option replaces two ordinary rows with one eleven-entry word.
Its five extra labels all lie in the old remainder. A consecutive run
of s replacements therefore saves 5s places in the remaining problem.
The proofs of fresh and separate ensure there are no coincident or
unavailable labels. The windows theorem gives the segment independently
of either hypothesis below.

H2 allows the replacements when the remainder has fewer than 13m/10
places. For m where that choice proves hard, one may instead give an
ordinary completion with at most 8m/5 places. Both choices use the
same square tests and require no constraint on the far end.
-/

/-- The original finite range, reusable from the matching reduction. -/
def H1 : Prop := ∀ m : ℕ, 129 < m → m ≤ 252 → 3 ∣ m →
  ∃ r : ℕ, m ≤ 12*r ∧ 3*r ≤ m ∧
    let t := (m:ℤ)-3*r
    let l := 2*m-3*r
    ∃ c : ℕ → ℤ, c 0 = t+1 ∧ c 1 = t+2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 2*t ∨ ¬ 6 ∣ x) → (x ≤ t ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        ∃ i < l, c (i+2) = x) ∧
      ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
               IsSquare (c (i+1)^2 + 4*c i*c (i+2))

/-- Choose a band of insertions, or take s = 0 at a balanced cut.
The complement starts after the incoming pair 3b+1,3b+2. -/
def H2 : Prop := ∀ m : ℕ, 252 < m → 3 ∣ m →
  ∃ u s b : ℕ, ((s = 0 ∧ 5*b ≤ m) ∨
        (0 < s ∧ m < 24*u ∧ 20*(u+s-1) ≤ m ∧ b < 2*u)) ∧
    let l := m+3*b-5*s
    ∃ c : ℕ → ℤ, c 0 = 3*(b:ℤ)+1 ∧ c 1 = 3*(b:ℤ)+2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 6*(b:ℤ) ∨ ¬ 6 ∣ x) → (x ≤ 3*(b:ℤ) ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        (∀ a : ℕ, u ≤ a → a < u+s →
            x ≠ 18*(a:ℤ)-3 ∧ x ≠ 24*a+44 ∧ x ≠ 6*a+15 ∧
            x ≠ 30*a+50 ∧ x ≠ 36*a+15) →
        ∃ i < l, c (i+2) = x) ∧
      ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨ IsSquare (c (i+1)^2 + 4*c i*c (i+2))

/-- Prepend one ordinary descending row. -/
theorem plain (u : ℤ) (l : ℕ) (c : ℕ → ℤ)
    (h₀ : c 0 = 3*u+1) (h₁ : c 1 = 3*u+2)
    (ok : ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨ IsSquare (c (i+1)^2 + 4*c i*c (i+2))) :
    ∃ d : ℕ → ℤ, d 0 = 3*u+4 ∧ d 1 = 3*u+5 ∧
      (∀ x : ℤ, (x = 6*u+6 ∨ x = 3*u+1 ∨ x = 3*u+2) →
        ∃ i < 3, d (i+2) = x) ∧
      (∀ i, d (i+3) = c i) ∧
      ∀ i < l+3, IsSquare (d (i+1)^2 - 4*d i*d (i+2)) ∨ IsSquare (d (i+1)^2 + 4*d i*d (i+2)) := by
  let d : ℕ → ℤ
    | 0 => 3*u+4
    | 1 => 3*u+5
    | 2 => 6*u+6
    | i+3 => c i
  have tail : ∀ i, d (i+3) = c i := fun _ => rfl
  refine ⟨d, rfl, rfl, ?_, tail, ?_⟩
  · intro x hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, h₀⟩
    · exact ⟨2, by decide, h₁⟩
  · intro i hi
    by_cases h : i < 3
    · interval_cases i
      · right
        refine ⟨9*u+11, ?_⟩
        simp only [d]; ring
      · left
        refine ⟨4, ?_⟩
        simp only [d, h₀]; ring
      · right
        refine ⟨9*u+7, ?_⟩
        simp only [d, h₀, h₁]; ring
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+3 := ⟨i-3, by omega⟩
      rw [show j+3+1=j+1+3 by omega, show j+3+2=j+2+3 by omega,
        tail, tail, tail]
      exact ok j (by omega)

/-- Prepend two descending rows with five extra entries in the second.
The first two inputs of the old path suffice for all eleven new windows. -/
theorem insertFive (u : ℤ) (l : ℕ) (c : ℕ → ℤ)
    (h₀ : c 0 = 6*u-2) (h₁ : c 1 = 6*u-1)
    (ok : ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨ IsSquare (c (i+1)^2 + 4*c i*c (i+2))) :
    ∃ d : ℕ → ℤ, d 0 = 6*u+4 ∧ d 1 = 6*u+5 ∧
      (∀ x : ℤ, (x = 12*u+6 ∨ x = 6*u+1 ∨ x = 36*u+15 ∨ x = 30*u+50 ∨ x = 6*u+15 ∨ x = 24*u+44 ∨ x = 18*u-3 ∨ x = 6*u+2 ∨ x = 12*u ∨ x = 6*u-2 ∨ x = 6*u-1) →
        ∃ i < 11, d (i+2) = x) ∧
      (∀ i, d (i+11) = c i) ∧
      ∀ i < l+11, IsSquare (d (i+1)^2 - 4*d i*d (i+2)) ∨ IsSquare (d (i+1)^2 + 4*d i*d (i+2)) := by
  let d : ℕ → ℤ
    | 0 => 6*u+4
    | 1 => 6*u+5
    | 2 => 12*u+6
    | 3 => 6*u+1
    | 4 => 36*u+15
    | 5 => 30*u+50
    | 6 => 6*u+15
    | 7 => 24*u+44
    | 8 => 18*u-3
    | 9 => 6*u+2
    | 10 => 12*u
    | i+11 => c i
  have tail : ∀ i, d (i+11) = c i := fun _ => rfl
  refine ⟨d, rfl, rfl, ?_, tail, ?_⟩
  · intro x hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨9, by decide, h₀⟩
    · exact ⟨10, by decide, h₁⟩
  · intro i hi
    by_cases h : i < 11
    · interval_cases i
      · right
        refine ⟨18*u+11, ?_⟩
        simp only [d]; ring
      · left
        refine ⟨4, ?_⟩
        simp only [d]; ring
      · right
        refine ⟨42*u+19, ?_⟩
        simp only [d]; ring
      · left
        refine ⟨24*u-5, ?_⟩
        simp only [d]; ring
      · left
        refine ⟨6*u+40, ?_⟩
        simp only [d]; ring
      · right
        refine ⟨54*u+95, ?_⟩
        simp only [d]; ring
      · left
        refine ⟨12*u+46, ?_⟩
        simp only [d]; ring
      · right
        refine ⟨30*u+19, ?_⟩
        simp only [d]; ring
      · right
        refine ⟨30*u-2, ?_⟩
        simp only [d]; ring
      · left
        refine ⟨4, ?_⟩
        simp only [d, h₀]; ring
      · right
        refine ⟨18*u-2, ?_⟩
        simp only [d, h₀, h₁]; ring
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+11 := ⟨i-11, by omega⟩
      rw [show j+11+1=j+1+11 by omega, show j+11+2=j+2+11 by omega,
        tail, tail, tail]
      exact ok j (by omega)

/-- Raise the cutoff through ordinary rows. The predicate R records
the labels reserved for the later insertions. -/
theorem ordinaryRows (m b j l : ℕ) (hb : b ≤ j) (R : ℤ → Prop)
    (c : ℕ → ℤ) (h₀ : c 0 = 3*(b:ℤ)+1) (h₁ : c 1 = 3*(b:ℤ)+2)
    (cover : ∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 6*(b:ℤ) ∨ ¬ 6 ∣ x) → (x ≤ 3*(b:ℤ) ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        R x → ∃ i < l, c (i+2) = x)
    (ok : ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
                   IsSquare (c (i+1)^2 + 4*c i*c (i+2))) :
    ∃ d : ℕ → ℤ, d 0 = 3*(j:ℤ)+1 ∧ d 1 = 3*(j:ℤ)+2 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 6*(j:ℤ) ∨ ¬ 6 ∣ x) → (x ≤ 3*(j:ℤ) ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        R x → ∃ i < l+3*(j-b), d (i+2) = x) ∧
      ∀ i < l+3*(j-b), IsSquare (d (i+1)^2 - 4*d i*d (i+2)) ∨
                         IsSquare (d (i+1)^2 + 4*d i*d (i+2)) := by
  induction j, hb using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, mul_zero, add_zero]
    exact ⟨c,h₀,h₁,cover,ok⟩
  | succ j hj ih =>
    obtain ⟨e,e₀,e₁,ec,et⟩ := ih
    obtain ⟨d,d₀,d₁,dc,tail,dt⟩ := plain j _ e e₀ e₁ et
    refine ⟨d, by omega, by omega, ?_, fun i hi => dt i (by omega)⟩
    intro x hx hy hx6 hx3 hR
    by_cases h : x = 6*(j:ℤ)+6 ∨ x = 3*(j:ℤ)+1 ∨ x = 3*(j:ℤ)+2
    · obtain ⟨i,hi,he⟩ := dc x h
      exact ⟨i,by omega,he⟩
    · obtain ⟨i,hi,he⟩ := ec x hx hy (by omega) (by omega) hR
      exact ⟨i+3,by omega,by rw [show i+3+2=i+2+3 by omega,tail,he]⟩

/-- Each pair of decorated rows adds eleven labels and consumes one
reservation. The segment below the initial incoming pair can be arbitrary. -/
theorem decoratedRows (m u v j l : ℕ) (hu : u ≤ j) (hj : j ≤ v)
    (c : ℕ → ℤ) (h₀ : c 0 = 6*(u:ℤ)-2) (h₁ : c 1 = 6*(u:ℤ)-1)
    (cover : ∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 12*(u:ℤ)-6 ∨ ¬ 6 ∣ x) → (x ≤ 6*(u:ℤ)-3 ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        (∀ a : ℕ, u ≤ a → a < v →
          x ≠ 18*(a:ℤ)-3 ∧ x ≠ 24*a+44 ∧ x ≠ 6*a+15 ∧
          x ≠ 30*a+50 ∧ x ≠ 36*a+15) →
        ∃ i < l, c (i+2) = x)
    (ok : ∀ i < l, IsSquare (c (i+1)^2 - 4*c i*c (i+2)) ∨
                   IsSquare (c (i+1)^2 + 4*c i*c (i+2))) :
    ∃ d : ℕ → ℤ, d 0 = 6*(j:ℤ)-2 ∧ d 1 = 6*(j:ℤ)-1 ∧
      (∀ x : ℤ, 1 ≤ x → x ≤ 2*(m:ℤ) →
        (x ≤ 12*(j:ℤ)-6 ∨ ¬ 6 ∣ x) → (x ≤ 6*(j:ℤ)-3 ∨ (m:ℤ) < x ∨ 3 ∣ x) →
        (∀ a : ℕ, j ≤ a → a < v →
          x ≠ 18*(a:ℤ)-3 ∧ x ≠ 24*a+44 ∧ x ≠ 6*a+15 ∧
          x ≠ 30*a+50 ∧ x ≠ 36*a+15) →
        ∃ i < l+11*(j-u), d (i+2) = x) ∧
      ∀ i < l+11*(j-u), IsSquare (d (i+1)^2 - 4*d i*d (i+2)) ∨
                          IsSquare (d (i+1)^2 + 4*d i*d (i+2)) := by
  induction j, hu using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, mul_zero, add_zero]
    exact ⟨c,h₀,h₁,cover,ok⟩
  | succ j hu ih =>
    obtain ⟨e,e₀,e₁,ec,et⟩ := ih (by omega)
    obtain ⟨d,d₀,d₁,dc,tail,dt⟩ := insertFive j _ e e₀ e₁ et
    refine ⟨d, by omega, by omega, ?_, fun i hi => dt i (by omega)⟩
    intro x hx hy hx6 hx3 hR
    by_cases h : x = 12*(j:ℤ)+6 ∨ x = 6*j+1 ∨ x = 36*j+15 ∨
        x = 30*j+50 ∨ x = 6*j+15 ∨ x = 24*j+44 ∨ x = 18*j-3 ∨
        x = 6*j+2 ∨ x = 12*j ∨ x = 6*j-2 ∨ x = 6*j-1
    · obtain ⟨i,hi,he⟩ := dc x h
      exact ⟨i,by omega,he⟩
    · have res : ∀ a : ℕ, j ≤ a → a < v →
          x ≠ 18*(a:ℤ)-3 ∧ x ≠ 24*a+44 ∧ x ≠ 6*a+15 ∧
          x ≠ 30*a+50 ∧ x ≠ 36*a+15 := by
        intro a ha hv
        rcases eq_or_lt_of_le ha with rfl | lt
        · omega
        · exact hR a (by omega) hv
      obtain ⟨i,hi,he⟩ := ec x hx hy (by omega) (by omega) res
      exact ⟨i+11,by omega,by rw [show i+11+2=i+2+11 by omega,tail,he]⟩

/-- Every reserved label really lies in the original complement, regardless
of the cutoff. Three are odd multiples of three. The other two are even
numbers above m that are two modulo three. -/
theorem fresh (m a b : ℕ) (hm : 252 < m) (lo : m < 24*a) (hi : 20*a ≤ m)
    (x : ℤ) (hx : x = 18*(a:ℤ)-3 ∨ x = 24*a+44 ∨ x = 6*a+15 ∨
                  x = 30*a+50 ∨ x = 36*a+15) :
    1 ≤ x ∧ x ≤ 2*(m:ℤ) ∧ (x ≤ 6*(b:ℤ) ∨ ¬ 6 ∣ x) ∧
      (x ≤ 3*(b:ℤ) ∨ (m:ℤ) < x ∨ 3 ∣ x) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The five progressions have no collisions on the whole allowed band. -/
theorem separate (m a b : ℕ) (hm : 252 < m)
    (ha : m < 24*a) (ha' : 20*a ≤ m) (hb : m < 24*b) (hb' : 20*b ≤ m) :
    let f := fun (z : ℤ) (i : Fin 5) =>
      ![18*z-3,24*z+44,6*z+15,30*z+50,36*z+15] i
    ∀ i j : Fin 5, f a i = f b j → a = b ∧ i = j := by
  intro f i j
  fin_cases i <;> fin_cases j <;> simp [f] <;> omega

/-- The band in the large hypothesis always contains room for at least
two consecutive choices. -/
theorem available (m : ℕ) (hm : 252 < m) : m < 24*(m/24+1) ∧
    20*(m/24+2) ≤ m := by omega

/-- Unconditional finite segment, with an explicit eleven-position
window for each index in [u,v). The final incoming pair of a shorter
path is included, so concatenation needs no additional join lemma. -/
theorem windows (u v : ℕ) (hu : u ≤ v) :
    ∃ d : ℕ → ℤ, d 0 = 6*(v:ℤ)-2 ∧ d 1 = 6*(v:ℤ)-1 ∧
      (∀ a : ℕ, u ≤ a → a < v → ∀ x : ℤ,
        (x = 12*(a:ℤ)+6 ∨ x = 6*a+1 ∨ x = 36*a+15 ∨ x = 30*a+50 ∨
         x = 6*a+15 ∨ x = 24*a+44 ∨ x = 18*a-3 ∨ x = 6*a+2 ∨
         x = 12*a ∨ x = 6*a-2 ∨ x = 6*a-1) →
        ∃ i < 11, d (11*(v-a-1)+i+2) = x) ∧
      ∀ i < 11*(v-u), IsSquare (d (i+1)^2 - 4*d i*d (i+2)) ∨
                         IsSquare (d (i+1)^2 + 4*d i*d (i+2)) := by
  induction v, hu using Nat.le_induction with
  | base =>
    refine ⟨fun i => 6*(u:ℤ)-2+i, by simp, by simp; ring, ?_, ?_⟩
    · intro a ha hb
      omega
    · intro i hi
      omega
  | succ v hv ih =>
    obtain ⟨c,h₀,h₁,hc,ok⟩ := ih
    obtain ⟨d,d₀,d₁,dc,tail,dt⟩ := insertFive v _ c h₀ h₁ ok
    refine ⟨d, by omega, by omega, ?_, fun i hi => dt i (by omega)⟩
    intro a ha hb x hx
    rcases eq_or_lt_of_le (show a ≤ v by omega) with rfl | lt
    · simpa using dc x hx
    · obtain ⟨i,hi,he⟩ := hc a ha lt x hx
      exact ⟨i, hi, by rw [show 11*(v+1-a-1)+i+2=11*(v-a-1)+i+2+11 by omega, tail, he]⟩

/-- With at least one insertion the complement accounts for strictly
less than 65 percent of the 2m positive labels. -/
theorem complementSize (m u s b : ℕ) (hs : 0 < s) (hu : m < 24*u)
    (hv : 20*(u+s-1) ≤ m) (hb : b < 2*u) :
    0 < m+3*b-5*s ∧ 10*(m+3*b-5*s) < 13*m := by omega

theorem main : H1 → H2 → OMA.R_mo_514678_R3.H1 := by
  intro small large m hm h3
  by_cases low : m ≤ 252
  · exact small m hm low h3
  obtain ⟨u,s,b,mode,c,c₀,c₁,cover,ok⟩ := large m (by omega) h3
  rcases mode with ⟨hs,hb⟩ | ⟨hs,hu,hv,hb⟩
  · let r := m/3-b
    have rt : (m:ℤ)-3*r = 3*b := by dsimp [r]; omega
    have len : 2*m-3*r = m+3*b-5*s := by dsimp [r]; omega
    refine ⟨r, by omega, by omega, c, by omega, by omega, ?_, ?_⟩
    · intro x hx hy hx6 hx3
      rw [len]
      exact cover x hx hy (by omega) (by omega) (fun a h h' => by omega)
    · rw [len]
      exact ok
  let l := m+3*b-5*s
  let R := fun x : ℤ => ∀ a : ℕ, u ≤ a → a < u+s →
      x ≠ 18*(a:ℤ)-3 ∧ x ≠ 24*a+44 ∧ x ≠ 6*a+15 ∧
      x ≠ 30*a+50 ∧ x ≠ 36*a+15
  obtain ⟨e,e₀,e₁,ec,et⟩ :=
    ordinaryRows m b (2*u-1) l (by omega) R c c₀ c₁ cover ok
  have eq1 : 3*((2*u-1:ℕ):ℤ) = 6*(u:ℤ)-3 := by omega
  have eq2 : 6*((2*u-1:ℕ):ℤ) = 12*(u:ℤ)-6 := by omega
  rw [eq1, eq2] at ec
  obtain ⟨d,d₀,d₁,dc,dt⟩ :=
    decoratedRows m u (u+s) (u+s) _ (by omega) (by omega) e
      (by omega) (by omega) ec et
  let r := m/3+1-2*(u+s)
  have rt : (m:ℤ)-3*r = 6*((u+s:ℕ):ℤ)-3 := by dsimp [r]; omega
  have len : 2*m-3*r = l+3*(2*u-1-b)+11*(u+s-u) := by dsimp [r,l]; omega
  refine ⟨r, by omega, by omega, d, by omega, by omega, ?_, ?_⟩
  · intro x hx hy hx6 hx3
    rw [len]
    exact dc x hx hy (by omega) (by omega) (fun a h h' => by omega)
  · rw [len]
    exact dt

end OMA.R_mo_514678_R3_H1_R2
