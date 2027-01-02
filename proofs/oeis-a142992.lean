import OMAStatements.S_oeis_a142992

/-!
The conjectured type-C diagonal acceleration of log(2), Peter Bala (A142992).
The radial coefficient enumerator comes from the root-lattice shell model of
Bacher, de la Harpe and Venkov. The proof obtains the finite-square identity
and transfers the diagonal path to the alternating harmonic series.
-/

namespace OMA.S_oeis_a142992
open Filter Finset
noncomputable def B (n m:ℕ) := PowerSeries.coeff n (kernel^m)

lemma ker : kernel = 1 + PowerSeries.X + kernel*PowerSeries.X := by
  ext (_|_|n) <;> norm_num [kernel,PowerSeries.coeff_X]

lemma recB (n m:ℕ) : B (n+1) (m+1)=B (n+1) m+B n m+B n (m+1) := by
  have s : kernel^(m+1) = kernel^m + kernel^m*PowerSeries.X + kernel^(m+1)*PowerSeries.X := by
    linear_combination kernel^m*ker
  simpa [B] using congrArg (PowerSeries.coeff (n+1)) s

@[simp] lemma B0 (m:ℕ) : B 0 m=1 := by simp [B,kernel]
@[simp] lemma Bleft (n:ℕ) : B (n+1) 0=0 := by simp [B]
@[simp] lemma Bone (n:ℕ) : B (n+1) 1=2 := by simp [B,kernel]
lemma Btop (m:ℕ) : B 1 m=2*m := by
  induction m <;> simp [*,recB 0]
  ring
lemma Bnonneg (n m:ℕ) : 0≤B n m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    induction m with
    | zero => simp
    | succ m h => rw [recB];linarith [ih m,ih (m+1)]
lemma Btwo (n:ℕ) : B (n+1) 2=4*(n+1) := by
  induction n with
  | zero => norm_num [Btop]
  | succ n ih => rw [recB _ 1,ih];simp;ring
lemma Bthree (n:ℕ) : B (n+1) 3=4*(n+1)^2+2 := by
  induction n with
  | zero => norm_num [Btop]
  | succ n ih => rw [recB _ 2,ih];simp [Btwo];ring

lemma res (n m:ℕ) : (m:ℝ)*B n (m+1)=(n+1)*B (n+1) m+(n-m)*B n m := by
  induction n generalizing m with
  | zero => simp [Btop];ring
  | succ n ih =>
    induction m with
    | zero => simp
    | succ m sub =>
      rw [recB (n+1) m,recB n (m+1)]
      have := ih (m+1)
      push_cast at *
      linear_combination sub+this+ih m+((m:ℝ)-n)*recB n m

lemma dual (n m:ℕ) : B n (m+2)=B n m+2*B (m+1) n := by
  induction n generalizing m with
  | zero => norm_num
  | succ n ih =>
    induction m with
    | zero => simp [Btwo,Btop];ring
    | succ m sub =>
      rw [recB n (m+2),recB n m,recB (m+1) n]
      linarith [ih (m+1),ih m,sub]

noncomputable def t (i k:ℕ) := T (i+1) k
lemma tB (i k:ℕ) : t i k=B (i+1) (2*k+1)/2 := by
  induction k with
  | zero => simp [t,T,B,kernel]
  | succ k ih =>
    rw [show t i (k+1)=t i k+B (2*k+1+1) (i+1) from sum_range_succ _ _,ih,show 2*(k+1)+1=2*k+1+2 by omega]
    linarith [dual (i+1) (2*k+1)]
lemma tzero (i:ℕ) : t i 0=1 := by simp [tB]
lemma ttop (k:ℕ) : t 0 k=2*k+1 := by rw [tB,Btop];push_cast;ring
lemma tmono (i:ℕ) : Monotone (t i) := fun _ _ _ => by
  unfold t T
  exact sum_le_sum_of_subset_of_nonneg (by simpa) fun _ _ _ => Bnonneg _ _
lemma tone (i k:ℕ) : 1≤t i k := tzero i ▸ tmono i k.zero_le
lemma tpos (i k:ℕ) : 0<t i k := zero_lt_one.trans_le (tone i k)

lemma square (i k:ℕ) :
    (2*k+1-i:ℝ)*t i k-(2*k+3+i)*t i (k+1)-(i+1)*t (i+1) k+(i+1)*t (i+1) (k+1)=0 ∧
    (2*k-2*i-1:ℝ)*t i k-(2*k+1)*t i (k+1)-(2*k+2*i+5)*t (i+1) k+(2*k+1)*t (i+1) (k+1)=0 := by
  have a:=res (i+1) (2*k+1)
  have b:=res (i+1) (2*k+1+1)
  have c:=recB (i+1) (2*k+1)
  have d:=recB (i+1) (2*k+1+1)
  simp only [tB,show 2*(k+1)+1=2*k+1+2 by omega]
  push_cast at a b
  constructor
  · linear_combination (a-b-c+((i:ℝ)+1)*d)/2
  · linear_combination (2*a+(2*(k:ℝ)+1)*(c+d))/2

noncomputable def H (i k:ℕ) : ℝ := (-1)^i/((k+1)*t i k*t i (k+1))
noncomputable def V (i k:ℕ) : ℝ := (2*k+1)*(-1)^i/((i+1)*(i+2)*t i k*t (i+1) k)

lemma closed_square (i k:ℕ) : H i k+V i (k+1)=V i k+H (i+1) k := by
  obtain ⟨f,g⟩:=square i k
  have := (tpos i k).ne'
  have := (tpos i (k+1)).ne'
  have := (tpos (i+1) k).ne'
  have := (tpos (i+1) (k+1)).ne'
  unfold H V
  rw [pow_succ]
  push_cast
  field_simp
  linear_combination (((2*k+1)*t (i+1) (k+1)+(2*k-2*i-1)*t i k)*f-((i+1)*t (i+1) (k+1)+(2*k+1-i)*t i k)*g)/2

lemma diag_eq (i:ℕ) : H i (i+1)+V i (i+2)=diagonal i := by
  obtain ⟨f,g⟩:=square i (i+1)
  push_cast at f g
  change _ = _ / (_ * t i (i+1) * t (i+1) (i+2))
  unfold H V
  push_cast
  have := (tpos i (i+1)).ne'
  have := (tpos i (i+2)).ne'
  have := (tpos (i+1) (i+2)).ne'
  field_simp
  linear_combination ((4*(i:ℝ)+7)*f-((i:ℝ)+1)*g)/2

noncomputable def alt (n:ℕ) : ℝ := ∑ i ∈ range n, (-1:ℝ)^i/(i+1)
lemma alt_step (n:ℕ) : alt (n+1)=alt n+(-1:ℝ)^n/(n+1) := sum_range_succ _ _
lemma alt_even (n:ℕ) : alt (2*n)=(harmonic (2*n):ℝ)-(harmonic n:ℝ) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    simp [Nat.mul_succ,alt_step,ih,harmonic_succ,pow_succ,pow_mul]
    field_simp;ring

lemma alt_lim : Tendsto alt atTop (nhds (Real.log 2)) := by
  obtain ⟨l,h⟩:=Antitone.tendsto_alternating_series_of_tendsto_zero (f:=fun n:ℕ=>1/((n:ℝ)+1))
    (fun _ _ _=>by dsimp;gcongr) tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [mul_one_div] at h
  have up : Tendsto (2*· :ℕ→ℕ) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have adj:=((Real.tendsto_harmonic_sub_log.comp up).sub Real.tendsto_harmonic_sub_log).add_const (Real.log 2)
  rw [sub_self,zero_add] at adj
  rwa [tendsto_nhds_unique (adj.congr' ?_) (h.comp up)]
  filter_upwards [eventually_ne_atTop 0] with n hn
  show _ = alt (2*n)
  simp [alt_even,Real.log_mul,hn];ring

noncomputable def row (i k:ℕ) := ∑ j ∈ range k, H i j

lemma traverse (i k:ℕ) : row i k+V i k=V i 0+row (i+1) k := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    simp only [row,sum_range_succ] at ih ⊢
    linarith [closed_square i k]

lemma staircase (N:ℕ) :
    4/3+∑ i ∈ range N, diagonal i = alt N+alt (N+1)+row N (N+1) := by
  induction N with
  | zero => norm_num [alt,row,H,ttop]
  | succ N ih =>
    have h:=traverse N (N+2)
    rw [show row N (N+2)=row N (N+1)+H N (N+1) from sum_range_succ _ _] at h
    have a:alt (N+2)=alt N+V N 0 := by
      simp [alt_step,V,tzero,pow_succ];field_simp;ring
    rw [sum_range_succ,←diag_eq,a]
    linarith

lemma Hbound (i j:ℕ) : ‖H i j‖≤1/((i:ℝ)+1)^2 := by
  have p:=tpos i j
  have q:=tpos i (j+1)
  have h : ((i:ℝ)+1)^2≤t i (j+1) := le_trans (by rw [tB];norm_num [Bthree];nlinarith) (tmono i (by omega : 1≤j+1))
  rw [H,norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  exact h.trans (le_mul_of_one_le_left q.le (one_le_mul_of_one_le_of_one_le (by simp) (tone i j)))

lemma row_lim : Tendsto (fun n:ℕ=>row n (n+1)) atTop (nhds 0) := by
  refine squeeze_zero_norm (fun n=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
  refine (norm_sum_le_of_le _ fun j _=>Hbound n j).trans_eq ?_
  simp;field_simp

theorem result : Statement := by
  have h:=(alt_lim.add (alt_lim.comp (tendsto_add_atTop_nat 1))).add row_lim
  rw [add_zero,←two_mul] at h
  exact h.congr fun n=>(staircase n).symm
end OMA.S_oeis_a142992

theorem OMA.solution : type_of% @OMA.S_oeis_a142992.main := OMA.S_oeis_a142992.result
