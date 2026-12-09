import Dec2026Bounds.OddIntervalColoring.PartA
import Dec2026Bounds.OddIntervalColoring.PartB

namespace OddIntervalColoring.PartA

private theorem dist_repr (n x q r : ℕ) (he : x = n*q+r) (hr : r ≤ n) :
    distN n x = min r (n-r) := by
  unfold distN
  rw [he, Nat.mul_add_mod_self_left]
  rcases lt_or_eq_of_le hr with h|rfl
  · rw [Nat.mod_eq_of_lt h]
  · simp

private theorem highHalf_closed (N R q : ℕ) (hN : 1≤N) (hr : N≤2*R) (hR : R+q≤N-1) :
    ((min (R+q) (N-1-(R+q)):ℕ):ℤ) - (min R (N-R):ℕ) = -(q:ℤ)-1 := by
  rw [min_eq_right (show N-1-(R+q) ≤ R+q by omega),min_eq_right (show N-R ≤ R by omega)]
  omega

/-- A signed quotient digit gives the exact change in the nearest-multiple
distance when the period decreases by one. The short remainder is a=0,1,2. -/
private theorem signed_digit (p b l a : ℕ) (hp : 0<p) (hb : 0<b) (ha : a<3) (hl : l<2*p*b) :
    (distN (6*p*b-1) (p*(3*l+a)):ℤ) - distN (6*p*b) (p*(3*l+a)) = digit (l/b) := by
  let q := l/b/2
  let e := l/b%2
  let r := l%b
  have hr : r<b := Nat.mod_lt _ hb
  have hrepr : l=b*(2*q+e)+r := by dsimp [q,e,r]; rw [Nat.div_add_mod,Nat.div_add_mod]
  have he : e<2 := Nat.mod_lt _ (by decide)
  have hq : q<p := by
    dsimp [q]; rw [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith
  let N := 6*p*b
  let R := p*(3*(b*e+r)+a)
  have hN : 1 ≤ N := Nat.succ_le_of_lt (by dsimp [N]; positivity)
  have hx : p*(3*l+a) = N*q+R := by
    dsimp [N,R]
    calc _ = p*(3*(b*(2*q+e)+r)+a) := congrArg (fun w => p*(3*w+a)) hrepr
         _ = _ := by ring
  have hx' : p*(3*l+a) = (N-1)*q+(R+q) := by
    have he : N-1+1=N := by omega
    rw [hx]; nth_rw 1 [← he]; ring
  have hrr : 3*r+a+1≤3*b := by omega
  have hpm := Nat.mul_le_mul_left p hrr
  have hR : R+q ≤ N-1 := by
    dsimp [R,N]
    rcases (show e=0 ∨ e=1 by omega) with he|he <;> rw [he] <;>
      simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] <;>
      have hh : p*(3*r+a)+p≤3*p*b := by nlinarith only [hpm]
    all_goals
      apply Nat.le_sub_one_of_lt
      nlinarith only [hh,hq,Nat.zero_le (p*b)]
  have hRN : R ≤ N := (Nat.le_add_right R q).trans (hR.trans (Nat.sub_le ..))
  rw [dist_repr _ _ _ _ hx' hR, dist_repr _ _ _ _ hx hRN]
  change _ = (if e=0 then (q:ℤ) else -(q:ℤ)-1)
  by_cases he0 : e=0
  · rw [ite_eq_left he0]
    apply lowHalf
    dsimp [N,R]; rw [he0]; simp only [Nat.mul_zero,Nat.zero_add]
    nlinarith only [hpm,hq]
  · rw [ite_eq_right he0]
    have he1 : e=1 := by omega
    have hR' : N ≤ 2*R := by dsimp [R,N]; rw [he1]; simp; nlinarith
    exact highHalf_closed N R q hN hR' hR

theorem signed_head_exact (k y : ℕ) (hy : y/3 < 2^k) :
    (2:ℝ)^(k+1)*H k y = F k (y/3) := by
  unfold H F
  rw [← Finset.sum_range_reflect (fun i => (2:ℤ)^(i+1)*digit ((y/3)/2^i)) k,
    Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  let i := k-1-t
  have hi : t+i+1=k := by dsimp [i]; omega
  have hB : (2:ℕ)^k=2*2^t*2^i := by
    calc _=(2:ℕ)^(t+i+1) := by rw [hi]
         _=_ := by rw [pow_succ,pow_add]; ring
  have hN : 6*(2:ℕ)^t*2^i=3*2^k := by rw [hB]; ring
  have h := signed_digit (2^t) (2^i) (y/3) (y%3) (by positivity) (by positivity)
    (Nat.mod_lt _ (by decide)) (by simpa [←hB] using hy)
  rw [hN,Nat.div_add_mod] at h
  have hr : (distN (3*2^k-1) (2^t*y):ℝ) - distN (3*2^k) (2^t*y) =
      (digit ((y/3)/2^i):ℝ) := by exact_mod_cast h
  rw [hr]; change _ = ((↑((2:ℤ)^(i+1)*digit ((y/3)/2^i))) : ℝ)
  push_cast
  rw [show k+1=(t+1)+(i+1) by omega,pow_add]
  field_simp

private theorem paired_digits (k y : ℕ) (h : y%3≠0) :
    F (k+2) (4*y/3) = 4*F k (y/3)-2 := by
  rcases (show y%3=1 ∨ y%3=2 by omega) with he|he
  · rw [show 4*y/3=2*(2*(y/3))+1 by omega,F_odd,F_even]
    push_cast; ring
  · rw [show 4*y/3=2*(2*(y/3)+1) by omega,F_even,F_odd]
    push_cast; ring

private theorem paired_bound (k d y s : ℕ) (hy : y%3≠0)
    (h₀ : 4-7*(2:ℤ)^d ≤ 6*F k (y/3))
    (h₁ : 4-7*(2:ℤ)^(d+1) ≤ 6*F (k+1) (2*y/3)) :
    4-7*(2:ℤ)^(d+s) ≤ 6*F (k+s) (2^s*y/3) := by
  induction s using Nat.twoStepInduction with
  | zero => simpa using h₀
  | one => simpa using h₁
  | more s ih _ =>
    have hd : ¬3 ∣ 2^s := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have hm : (2^s*y)%3 ≠0 := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
      · exact hd h
      · exact hy (Nat.mod_eq_zero_of_dvd h)
    rw [show k+(s+2)=k+s+2 by omega,show d+(s+2)=d+s+2 by omega,pow_add (2:ℤ),pow_add (2:ℕ)]
    rw [show 2^s*2^2*y=4*(2^s*y) by ring,paired_digits _ _ hm]
    norm_num at *
    linarith

private theorem initial_digits (u d : ℕ) (hd : 1≤d) :
    let y := if d%2=0 then 2^d+1 else 2^d-1
    y%3 ≠ 0 ∧ 4-7*(2:ℤ)^d ≤ 6*F (u+d) (y/3) ∧
    4-7*(2:ℤ)^(d+1) ≤ 6*F (u+d+1) (2*y/3) := by
  let m := d/2
  have hv := E_value m
  have hz : (3:ℤ)*E m+1 = 2^(2*m) := by exact_mod_cast hv
  rcases Nat.mod_two_eq_zero_or_one d with he|he
  · have h : d=2*m := by dsimp [m]; omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have hm : 1 ≤ E m := by rw [h] at hp; omega
    dsimp only
    rw [ite_eq_left he,h, ← hv]
    rw [show (3*E m+1+1)/3=E m by omega, show 2*(3*E m+1+1)/3=2*E m+1 by omega,
      F_odd, F_E, pow_succ]
    omega
  · have h : d=2*m+1 := by dsimp [m]; omega
    dsimp only
    rw [ite_eq_right (by omega),h]
    simp only [pow_succ]
    rw [← hv]
    have h₀ : ((3*E m+1)*2-1)/3 = 2*E m := by omega
    have h₁ : 2*((3*E m+1)*2-1)/3 = 2*(2*E m) := by omega
    rw [h₀,h₁, show u+(2*m+1)=u+2*m+1 by omega,F_even,F_even,F_E]
    simp only [F_even,F_E]
    omega

/-- Uniform signed-remainder head bound at the nondivisible endpoint. -/
theorem signed_head_lower (k j s : ℕ) (hs : s<j) (hj : j≤k) :
    -7*(2:ℝ)^j ≤ 12*(2:ℝ)^k*H k (ndY (j-s) s) := by
  let d := j-s
  let y := if d%2=0 then 2^d+1 else 2^d-1
  have hy : ndY d s=2^s*y := by dsimp [ndY,y]; split_ifs <;> rfl
  have hds : d+s=j := by dsimp [d]; omega
  have hsd : s+d=j := by omega
  have hsum : k-j+d+s=k := by omega
  have ⟨h₀,h₁,h₂⟩ := initial_digits (k-j) d (by dsimp [d];omega)
  have HF := paired_bound (k-j+d) d y s h₀ h₁ h₂
  rw [hds,hsum,←hy] at HF
  have hle : y≤2^d+1 := by dsimp [y]; split_ifs; exact le_rfl; exact (Nat.sub_le ..).trans (Nat.le_succ _)
  have ha := Nat.mul_le_mul_left (2^s) hle
  rw [Nat.mul_add,← pow_add,hsd,Nat.mul_one,←hy] at ha
  have hb := Nat.pow_le_pow_right (by decide : 0<2) hj
  have hc := Nat.pow_le_pow_right (by decide : 0<2) hs.le
  have hp : 0<(2:ℕ)^k := by positivity
  have hh := signed_head_exact k (ndY d s) (by omega)
  have Hreal : 4-7*(2:ℝ)^j ≤ 6*(F k (ndY d s/3):ℝ) := by exact_mod_cast HF
  rw [← hh,pow_succ] at Hreal
  change -7*(2:ℝ)^j ≤ 12*(2:ℝ)^k*H k (ndY d s)
  linarith

theorem signed_head_left (k j s : ℕ) (hs : s<j) (hj : j≤k) : -7/12 ≤ H k (ndY (j-s) s) := by
  have h := signed_head_lower k j s hs hj
  have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  by_contra! hn
  nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < (2:ℝ)^k) (sub_neg.mpr hn)]

theorem signed_head_right (k j s : ℕ) (hs : s<j) (hj : j<k) : -7/24 ≤ H k (ndY (j-s) s) := by
  have h := signed_head_lower k j s hs hj.le
  have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j+1≤k by omega)
  rw [pow_succ] at hle
  by_contra! hn
  nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < (2:ℝ)^k) (sub_neg.mpr hn)]

/-- Nondivisibility certifies the two possible signed remainders modulo one. -/
theorem nd_nondivisible (d s : ℕ) (hd : 1≤d) : ¬3 ∣ ndY d s := by
  let y := if d%2=0 then 2^d+1 else 2^d-1
  have hy : ndY d s=2^s*y := by dsimp [ndY,y]; split_ifs <;> rfl
  rw [hy]
  have h := (initial_digits 0 d hd).1
  exact fun hc => (Nat.prime_three.dvd_mul.mp hc).elim
    (fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
    (fun hd => h (Nat.mod_eq_zero_of_dvd hd))

/-- Reduce the actual Takagi tail, at the nondivisible endpoint, to a point
in [3/16,1/2], using the period and reflection of the exact real series. -/
theorem signed_tail_half (k j s : ℕ) (hk : 3≤k) (hj : j≤k) (hs : s<j) :
    1/2 ≤ takagi ((2:ℝ)^k*(ndY (j-s) s:ℝ)/(3*2^k-1)) := by
  let y := ndY (j-s) s
  let B := (2:ℝ)^k
  let n := 3*B-1
  have hB : 8 ≤ B := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    norm_num at this; exact this
  have hn : 0 < n := by dsimp [n]; linarith
  have upper : (y:ℝ) ≤ 5*B/4 := by
    have hds : (2:ℝ)^s*2^(j-s) = 2^j := by rw [←pow_add,show s+(j-s)=j by omega]
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    change (2:ℝ)^j≤B at hle
    dsimp [y,ndY]; split_ifs with he
    · push_cast
      have h₄ := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 2≤j-s by omega)
      norm_num at h₄
      nlinarith [mul_nonneg (by positivity : (0:ℝ)≤2^s) (sub_nonneg.mpr h₄)]
    · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub (Nat.one_le_two_pow)]
      push_cast
      nlinarith [show (0:ℝ) ≤ 2^s by positivity]
  let δ := (y:ℝ)/(3*n)
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hδ' : δ≤7/48 := by
    change (y:ℝ)/(3*n)≤_
    rw [div_le_iff₀ (by positivity)]
    dsimp [n]; linarith
  have harg : B*(y:ℝ)/n = (y:ℝ)/3+δ := by
    dsimp [δ]
    rw [div_eq_iff hn.ne',add_mul,← div_div,div_mul_cancel₀ _ hn.ne']
    dsimp [n]; ring
  change 1/2 ≤ takagi (B*(y:ℝ)/n)
  rw [harg]
  have hrepr : (y:ℝ)/3 + δ = ((y%3:ℕ):ℝ)/3 + δ + ((y/3:ℕ):ℝ) := by
    have h : ((y%3:ℕ):ℝ)+3*((y/3:ℕ):ℝ)=y := by exact_mod_cast Nat.mod_add_div y 3
    linarith
  rw [hrepr,← Int.cast_natCast (y/3),takagi_period]
  have hnd : y%3≠0 := fun h => nd_nondivisible (j-s) s (by omega) (Nat.dvd_of_mod_eq_zero h)
  rcases (show y%3=1 ∨ y%3=2 by omega) with he|he
  · rw [he]; apply takagi_half_of_mem <;> norm_num <;> linarith
  · rw [he]; push_cast
    rw [show 2/3+δ=1-(1/3-δ) by ring,takagi_reflect]
    exact takagi_half_of_mem (by linarith) (by linarith)

end OddIntervalColoring.PartA




