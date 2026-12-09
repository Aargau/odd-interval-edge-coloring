module
public import Dec2026Bounds.OddIntervalColoring.AnalyticBounds
public import Dec2026Bounds.OddIntervalColoring.PartA

@[expose] public section
namespace OddIntervalColoring.PartA
noncomputable section

private theorem sum_bridge (k y : ℕ) :
    H k y = (partialV (3*2^k-1) y k:ℝ) - partialV (3*2^k) y k := by
  unfold H partialV distN
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [div_pow, one_pow]
  ring

private theorem ramp (c : ℕ) (x : ℝ) (hx : 0 ≤ x) (hc : (2:ℝ)^c*x ≤ 1) :
    takagi x = c*x + (1/2)^c * takagi (2^c*x) := by
  induction c generalizing x with
  | zero => simp
  | succ c ih =>
    have hc' : (2:ℝ)^c*(2*x) ≤ 1 := by simpa [pow_succ,mul_assoc] using hc
    have hpow : (1:ℝ) ≤ 2^c := one_le_pow₀ (by norm_num)
    rw [takagi_step, tent_left hx (by nlinarith [mul_le_mul_of_nonneg_right hpow (show 0≤2*x by positivity)]),
      ih (2*x) (by positivity) hc', pow_succ, pow_succ, Nat.cast_succ, mul_assoc]
    ring_nf

/-- Subtract the dyadic benchmark, dispose of the integer-period tail,
and normalize by the reduced Takagi argument. -/
theorem normalized_tail (k y c : ℕ) (hd : 3 ∣ y) (hc :
    (2:ℝ)^c * y / (3*((3:ℝ)*2^k-1)) ≤ 1) :
    let B : ℝ := 2^k
    let n : ℕ := 3*2^k-1
    let u : ℝ := 2^c * y / (3*(3*B-1))
    6*B*u*(V n y - V (3*2^k) y - H k y) = y*(c*u+takagi u) := by
  dsimp only
  let N : ℕ := 3*2^k
  let n := N-1
  let B : ℝ := 2^k
  have hN : 0<N := by dsimp [N]; positivity
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hn : 0<n := by dsimp [n,N]; have := (Nat.one_le_pow k 2 (by decide)); omega
  have eN : (N:ℝ)=3*B := by simp [N,B]
  have en : (n:ℝ)=3*B-1 := by dsimp [n]; rw [Nat.cast_sub (by omega),eN]; norm_num
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb : B ≠ 0 := by linarith
  rcases hd with ⟨l,rfl⟩
  let y := 3*l
  let x := (y:ℝ)/(3*n)
  let u := (2:ℝ)^c*x
  have hy : (y:ℝ)=3*l := by simp [y]
  have hu : u = (2:ℝ)^c*y/(3*(3*B-1)) := by dsimp [u,x]; rw [en]; ring
  have hu1 : u ≤ 1 := by rw [hu]; exact hc
  have hu' := ramp c x (by dsimp [x]; positivity) hu1
  change takagi x = c*x+(1/2)^c*takagi u at hu'
  have ea : B*((y:ℝ)/n) = x+(l:ℤ) := by
    dsimp [x]; push_cast; rw [hy]; field_simp [ne_of_gt hn']; rw [en]; ring
  have eb : B*((y:ℝ)/N) = (0:ℝ)+(l:ℤ) := by
    push_cast; rw [hy,eN]; field_simp; ring
  have he : V n y - V N y - H k y = (n:ℝ)/2*(1/2)^k*takagi x := by
    rw [V_split n y k hn, V_split N y k hN, sum_bridge]
    change _ + _ * takagi (B*(_/n)) - (_ + _ * takagi (B*(_/N))) - _ = _
    rw [ea,eb,takagi_period,takagi_period,takagi_zero]
    ring
  change 6*B*((2:ℝ)^c*y/(3*(3*B-1)))*(V n y - V N y - H k y)=
    (y:ℝ)*(c*((2:ℝ)^c*y/(3*(3*B-1)))+takagi _)
  rw [← hu,he,hu']
  have hkInv : (1/2:ℝ)^k=1/B := by simp [B]
  have hcInv : (1/2:ℝ)^c=1/2^c := by simp
  rw [hkInv,hcInv]
  dsimp [u,x]
  field_simp
  ring

private def v (k : ℕ) : ℝ := 4*2^k/(3*(3*2^k-1))
private def w (d : ℕ) : ℝ := 1/2^d

private theorem v_bounds {k : ℕ} (hk : 7 ≤ k) : 4/9 ≤ v k ∧ v k ≤ 512/1149 := by
  have hb : (128:ℝ) ≤ 2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hk
  have hpos : 0 < 3*((3:ℝ)*2^k-1) := by linarith
  unfold v
  constructor
  · apply (le_div_iff₀ hpos).2; linarith
  · apply (div_le_iff₀ hpos).2; linarith

private theorem w_bounds {d e : ℕ} (he : e ≤ d) : 0 < w d ∧ w d ≤ 1/2^e := by
  unfold w
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)⟩

private theorem tent_lower (x : ℝ) : tent x ≤ takagi x := by
  simpa using takagi_lower_terms x 1

private theorem near_half {x : ℝ} (lo : 7/16 ≤ x) (hi : x ≤ 1/2) :
    3/2-2*x ≤ takagi x := by
  have ht := takagi_lower_terms x 4
  norm_num [Finset.sum_range_succ] at ht
  rw [tent_left (by linarith) hi, tent_right (by linarith) (by linarith),
    tent_center (4*x) 2 (by push_cast; linarith) (by push_cast; linarith),
    tent_center (8*x) 4 (by push_cast; linarith) (by push_cast; linarith)] at ht
  norm_num at ht
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at ht
  linarith

private theorem even_score {k d : ℕ} (hk : 7≤k) (hd : 1≤d) (hd' : d≤k)
    {a : ℝ} (ha : a ≤ 19/8) (h1 : k=d+1 → a≤9/4) (h0 : k=d → a≤0) :
    let u := v k*(1-w d)
    0<u ∧ u≤1 ∧ a*u < ((k:ℝ)-d)*u+takagi u := by
  obtain ⟨vmin,vmax⟩ := v_bounds hk
  obtain ⟨wpos,whi⟩ := w_bounds hd
  norm_num at whi
  let u := v k*(1-w d)
  have up : 0<u := mul_pos (by linarith) (by linarith)
  have umax : u ≤ 512/1149 := by dsimp [u]; nlinarith [mul_pos (show 0<v k by linarith) wpos]
  refine ⟨up, by linarith, ?_⟩
  change a*u < _*u+takagi u
  have ht := tent_lower u
  rw [tent_left up.le (by linarith)] at ht
  rcases lt_or_eq_of_le hd' with hdk | rfl
  · by_cases h : k = d+1
    · have hd6 : 6≤d := by omega
      have ww := (w_bounds hd6).2
      norm_num at ww
      have ulo : 3/8≤u := by
        dsimp [u]; nlinarith only [mul_le_mul_of_nonneg_right vmin (show 0≤1-w d by linarith),ww]
      have ht' := takagi_five_eighths ulo (by linarith)
      have hdiff : (k:ℝ)-d=1 := by rw [h]; push_cast; ring
      rw [hdiff]
      nlinarith only [mul_le_mul_of_nonneg_right (h1 h) up.le,umax,ht']
    · have h2 : 2 ≤ (k:ℝ)-d := by exact_mod_cast (by omega : (2:ℤ) ≤ (k:ℤ)-d)
      nlinarith only [mul_le_mul_of_nonneg_right h2 up.le,mul_le_mul_of_nonneg_right ha up.le,ht,up]
  · have h := h0 rfl
    simp; nlinarith only [mul_nonpos_of_nonpos_of_nonneg h up.le,ht,up]

private theorem odd_score {k d : ℕ} (hk : 7≤k) (hd : 1≤d) (hd' : d≤k)
    {a : ℝ} (ha : a ≤ 19/8) (h2 : k=d+2 → a≤9/4) (h0 : k≤d+1 → a≤0) :
    let u := v k*(1+w d)
    0<u ∧ u≤1 ∧ a*u < ((k:ℝ)-d-1)*u+takagi u := by
  obtain ⟨vmin,vmax⟩ := v_bounds hk
  obtain ⟨wpos,whi⟩ := w_bounds hd
  norm_num at whi
  let u := v k*(1+w d)
  have up : 0<u := mul_pos (by linarith) (by linarith)
  have umin : 4/9 ≤ u := by dsimp [u]; nlinarith [mul_nonneg (show 0≤v k by linarith) wpos.le]
  have umax : u ≤ 7/10 := by
    dsimp [u]; nlinarith only [mul_le_mul_of_nonneg_right vmax (show 0≤1+w d by linarith),whi]
  refine ⟨up, by linarith, ?_⟩
  change a*u < _*u+takagi u
  by_cases near : k ≤ d+2
  · have hd5 : 5≤d := by omega
    have ww := (w_bounds hd5).2
    norm_num at ww
    have uhigh : u ≤ 528/1149 := by
      dsimp [u]; nlinarith only [mul_le_mul_of_nonneg_right vmax (show 0≤1+w d by linarith),ww]
    have ht := near_half (by linarith : 7/16 ≤ u) (by linarith)
    by_cases h : k=d+2
    · have hdiff : (k:ℝ)-d-1=1 := by rw [h]; push_cast; ring
      rw [hdiff]
      nlinarith only [mul_le_mul_of_nonneg_right (h2 h) up.le,uhigh,ht]
    · have hdiff : (-1:ℝ) ≤ (k:ℝ)-d-1 := by exact_mod_cast (by omega : (-1:ℤ) ≤ (k:ℤ)-d-1)
      nlinarith only [mul_le_mul_of_nonneg_right hdiff up.le, mul_nonpos_of_nonpos_of_nonneg (h0 (by omega)) up.le,uhigh,ht]
  · have hdiff : (2:ℝ) ≤ (k:ℝ)-d-1 := by exact_mod_cast (by omega : (2:ℤ) ≤ (k:ℤ)-d-1)
    have ht := tent_lower u
    by_cases hu : u≤1/2
    · rw [tent_left up.le hu] at ht
      nlinarith only [mul_le_mul_of_nonneg_right hdiff up.le,mul_le_mul_of_nonneg_right ha up.le,ht,up]
    · rw [tent_right (by linarith) (by linarith)] at ht
      nlinarith only [mul_le_mul_of_nonneg_right hdiff up.le,mul_le_mul_of_nonneg_right ha up.le,ht,umax]

private theorem scaled_argument (k s d y : ℕ) (hj : s+d≤k) (sign : ℝ)
    (hy : (y:ℝ) = 2^s*(2^d+sign)) :
    (2:ℝ)^(k-(s+d)+2)*y/(3*(3*2^k-1)) = v k*(1+sign*w d) := by
  let c := k-(s+d)+2
  have hc : c+s+d = k+2 := by dsimp [c]; omega
  have hp : (2:ℝ)^c*2^s*2^d = 4*2^k := by
    rw [← pow_add,← pow_add,hc,pow_add]; ring
  have h' : (2:ℝ)^c * 2^s * (2^d+sign) = 4*2^k*(1+sign*w d) := by
    unfold w
    field_simp
    linear_combination (2^d+sign)*hp
  change 2^c*_/_=_
  rw [hy, ← mul_assoc,h']
  unfold v; ring

private theorem scaled_comparison (B u Y A D Hx eps c rem : ℝ)
    (hp : 0<B) (hu : 0<u) (hy : 0<Y) (hr : 0≤rem)
    (hTail : 6*B*u*(D-Hx)=Y*(c*u+takagi u))
    (hHead : 6*B*Hx = (A-c)*Y+rem)
    (hScore : 6*B*eps*u < A*u+takagi u) : eps*Y < D := by
  have ident : 6*B*u*(D-eps*Y) = Y*(A*u+takagi u-6*B*eps*u)+u*rem := by
    linear_combination hTail+u*hHead
  have pos := add_pos_of_pos_of_nonneg (mul_pos hy (sub_pos.mpr hScore)) (mul_nonneg hu.le hr)
  rw [← ident] at pos
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0<6*B*u)).mp pos)

private theorem two_even (m : ℕ) : ∃ l : ℕ, 2^(2*m)=3*l+1 := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨4*l+1,by rw [show 2*(m+1)=2*m+2 by omega,pow_add,hl]; ring⟩

/-- Strict divisible-neighbour comparison for an even exponent gap at k ≥ 7.
The parameter eps also gives the unshifted estimate on setting eps = 0. -/
theorem comparison_even (k s m : ℕ) (hk : 7≤k) (hm : 1≤m) (hj : s+2*m≤k)
    (eps : ℝ) (hmax : 6*2^k*eps ≤ 19/8)
    (hodd : Odd k → 6*2^k*eps ≤ 9/4) (hend : s+2*m=k → eps≤0) :
    let y := 2^(s+2*m)-2^s
    V (3*2^k) y + eps*y < V (3*2^k-1) y := by
  let d := 2*m
  let y := 2^(s+d)-2^s
  let c := k-(s+d)+2
  let B : ℝ := 2^k
  let u := v k*(1-w d)
  have hd : 1≤d := by dsimp [d]; omega
  have hj' : s+d≤k := hj
  have hb : 0<B := by dsimp [B]; positivity
  obtain ⟨l,hl⟩ := two_even m
  have he : (2:ℕ)^d=3*l+1 := hl
  have hy : y=3*(2^s*l) := by
    dsimp [y]; rw [pow_add,he,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]; ring
  have hr : (y:ℝ)=2^s*(2^d+(-1)) := by
    have heR : (2:ℝ)^d=3*l+1 := by exact_mod_cast he
    rw [hy]; push_cast; rw [heR]; ring
  have hypos : 0<(y:ℝ) := by
    have hpd : (2:ℝ) ≤ 2^d := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hd
    rw [hr]; exact mul_pos (by positivity) (by linarith)
  have hu : (2:ℝ)^c*y/(3*(3*B-1))=u := by
    simpa [u,sub_eq_add_neg] using scaled_argument k s d y hj' (-1) hr
  obtain ⟨up,umax,score⟩ := even_score hk hd (by omega : d≤k) hmax
    (fun h => hodd ⟨m,by dsimp [d] at h; omega⟩)
    (fun h => mul_nonpos_of_nonneg_of_nonpos (by positivity) (hend (by omega)))
  have hT := normalized_tail k y c ⟨_,hy⟩ (by rw [hu]; exact umax)
  dsimp only at hT
  rw [hu] at hT
  have hH := head_even k s m hj
  change H k y = _ at hH
  have hC : (c:ℝ)=k-s-d+2 := by
    dsimp [c]; rw [Nat.cast_add,Nat.cast_sub hj',Nat.cast_add]; ring
  have hHead : 6*B*H k y = (((k:ℝ)-d)-c)*y+0 := by
    rw [hC]
    have h := (eq_div_iff (by positivity)).mp hH
    change H k y*(6*B)=((s:ℝ)-2)*y at h
    linear_combination h
  have h := scaled_comparison B u y ((k:ℝ)-d) _ (H k y) eps c 0 hb up hypos
    (by norm_num) hT hHead score
  change V _ y + eps*y < V _ y
  linarith

/-- Strict divisible-neighbour comparison for an odd exponent gap at k ≥ 7.
The unit-step exception on the right is expressed by hexc. -/
theorem comparison_odd (k s m : ℕ) (hk : 7≤k) (hj : s+(2*m+1)≤k)
    (eps : ℝ) (hmax : 6*2^k*eps ≤ 19/8)
    (hodd : Odd k → 6*2^k*eps ≤ 9/4) (hend : s+(2*m+1)=k → eps≤0)
    (hexc : s=0 → k=2*m+2 → eps≤0) :
    let y := 2^(s+(2*m+1))+2^s
    V (3*2^k) y + eps*y < V (3*2^k-1) y := by
  let d := 2*m+1
  let y := 2^(s+d)+2^s
  let c := k-(s+d)+2
  let B : ℝ := 2^k
  let u := v k*(1+w d)
  have hd : 1≤d := by dsimp [d]; omega
  have hj' : s+d≤k := hj
  have hb : 0<B := by dsimp [B]; positivity
  obtain ⟨l,hl⟩ := two_even m
  have he : (2:ℕ)^d=(3*l+1)*2 := by dsimp [d]; rw [pow_succ,hl]
  have hy : y=3*(2^s*(2*l+1)) := by
    dsimp [y]; rw [pow_add,he]; ring
  have hr : (y:ℝ)=2^s*(2^d+1) := by dsimp [y]; push_cast; rw [pow_add]; ring
  have hypos : 0<(y:ℝ) := by rw [hr]; positivity
  have hu : (2:ℝ)^c*y/(3*(3*B-1))=u := by
    simpa [u] using scaled_argument k s d y hj' 1 hr
  obtain ⟨up,umax,score⟩ := odd_score hk hd (by omega : d≤k) hmax
    (fun h => hodd ⟨m+1,by dsimp [d] at h; omega⟩)
    (fun h => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
      by_cases h' : s+d=k
      · exact hend h'
      · exact hexc (by omega) (by dsimp [d] at h h'; omega)))
  have hT := normalized_tail k y c ⟨_,hy⟩ (by rw [hu]; exact umax)
  dsimp only at hT
  rw [hu] at hT
  have hH := head_odd k s m hj
  change H k y = _ at hH
  have hC : (c:ℝ)=k-s-d+2 := by
    dsimp [c]; rw [Nat.cast_add,Nat.cast_sub hj',Nat.cast_add]; ring
  have hHead : 6*B*H k y = (((k:ℝ)-d-1)-c)*y+3*2^s := by
    rw [hC]
    have h := (eq_div_iff (by positivity)).mp hH
    change H k y*(6*B)=((s:ℝ)-3)*y+3*2^s at h
    linear_combination h
  have h := scaled_comparison B u y ((k:ℝ)-d-1) _ (H k y) eps c (3*2^s) hb up hypos
    (by positivity) hT hHead score
  change V _ y + eps*y < V _ y
  linarith

#print axioms normalized_tail
#print axioms comparison_even
#print axioms comparison_odd
end
end OddIntervalColoring.PartA
