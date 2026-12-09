module
public import Dec2026Bounds.OddIntervalColoring.Benchmark

@[expose] public section
namespace OddIntervalColoring
noncomputable section

/-- On this signed interval the tent slopes at adjacent scales cancel. -/
theorem takagi_signed_pairs (r : ℕ) (d : ℝ) (lo : -1/3 ≤ 4^r*d) (hi : 4^r*d ≤ 2/3) :
    (4:ℝ)^r*(takagi (1/3+d)-2/3) = takagi (1/3+4^r*d)-2/3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at lo hi ⊢
    have h := takagi_split (1/3+4^r*d) 2
    norm_num [Finset.sum_range_succ] at h
    rw [tent_left (by linarith) (by linarith), tent_right (by linarith) (by linarith)] at h
    have he : 4*(1/3+4^r*d)=(1/3+4^r*4*d)+(1:ℤ) := by push_cast; ring
    rw [he,takagi_period] at h
    have h' := ih (by linarith) (by linarith)
    linarith

/-- The exact signed remainder can end below one quarter; four folds still give one half. -/
theorem takagi_signed_tail (s : ℕ) (e : ℝ) (lo : -7/48 ≤ 2^s*e) (hi : 2^s*e ≤ 7/48) :
    -1/3 ≤ (2:ℝ)^s*(takagi (1/3+e)-2/3) := by
  let r := s/2
  have hpow : (2:ℝ)^s=(4:ℝ)^r*2^(s%2) := by
    have h : s=2*r+s%2 := by dsimp [r]; omega
    conv_lhs => rw [h, pow_add, pow_mul]; norm_num
  rw [hpow] at lo hi ⊢
  rcases (show s%2=0 ∨ s%2=1 by omega) with h|h <;> rw [h] at lo hi ⊢ <;>
    norm_num at lo hi ⊢
  · have he := takagi_signed_pairs r e (by linarith) (by linarith)
    have ht := takagi_half_of_mem (x:=1/3+4^r*e) (by linarith) (by linarith)
    linarith
  · have he := takagi_signed_pairs r e (by linarith) (by linarith)
    have ht := takagi_half_of_mem (x:=1/3+4^r*e) (by linarith) (by linarith)
    linarith

/-- The nondivisible endpoint at normalized dyadic scale. -/
def ndBase (d : ℕ) : ℝ := 1/3+(if d%2=0 then 1 else -1)/(3*2^d)

/-- Doubling the normalized coordinate d times brings its signed remainder to a third. -/
theorem takagi_nd_compare (d s : ℕ) (e : ℝ) (he : 0 ≤ e)
    (he' : (2:ℝ)^s*2^d*e ≤ 7/48) :
    -1/3 ≤ (2:ℝ)^s*2^d*(takagi (ndBase d+e)-takagi (ndBase d)) ∧
    takagi (ndBase d) ≤ 2/3 := by
  let r := d/2
  let P := (4:ℝ)^r
  let S := (2:ℝ)^s
  have hp : 0 < P := by dsimp [P]; positivity
  have hs : 1 ≤ S := one_le_pow₀ (by norm_num)
  have he₁ := mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hp.le he)
  have hpow : (2:ℝ)^d = P * 2^(d%2) := by
    have h : d=2*r+d%2 := by dsimp [r]; omega
    conv_lhs => rw [h,pow_add,pow_mul]; norm_num [P]
  rcases (show d%2=0 ∨ d%2=1 by omega) with h|h
  · simp [h] at hpow
    have eP : P*(1/(3*P)+e) = 1/3+P*e := by field_simp
    have zP : P*(1/(3*P)) = 1/3 := by field_simp
    have hmax : S*P*e ≤ 7/48 := by simpa [S,hpow] using he'
    have h₁ := takagi_signed_pairs r (1/(3*P)+e) (by change -1/3 ≤ P*_; rw [eP]; nlinarith)
       (by change P*_ ≤ 2/3; rw [eP]; nlinarith)
    have h₀ := takagi_signed_pairs r (1/(3*P)) (by change -1/3 ≤ P*_; rw [zP]; norm_num)
       (by change P*_ ≤ 2/3; rw [zP]; norm_num)
    change P*_ = takagi (1/3+P*_)-2/3 at h₀ h₁
    rw [zP,show (1:ℝ)/3+1/3=1-1/3 by norm_num,takagi_reflect,takagi_third] at h₀
    rw [eP,show 1/3+(1/3+P*e)=1-(1/3+ -(P*e)) by ring,takagi_reflect] at h₁
    have ht := takagi_signed_tail s (-(P*e)) (by change -7/48 ≤ S*_; linarith)
       (by change S*_ ≤ 7/48; nlinarith [mul_nonneg (show 0 ≤ S*P by positivity) he])
    unfold ndBase
    rw [ite_eq_left h,hpow, add_assoc]
    have hb : takagi (1/3+1/(3*P)) = 2/3 := by nlinarith [mul_eq_zero.mp (show P*(takagi (1/3+1/(3*P))-2/3)=0 by linarith)]
    rw [hb]
    change -1/3 ≤ S*P*_ ∧ _
    constructor
    · change -1/3 ≤ S*_ at ht
      linear_combination ht - S*h₁
    · rfl
  · simp [h] at hpow
    have eP : P*(-1/(3*(P*2))+e) = -1/6+P*e := by field_simp; ring
    have zP : P*(-1/(3*(P*2))) = -1/6 := by field_simp; norm_num
    have hmax : S*(P*2)*e ≤ 7/48 := by simpa [S,hpow] using he'
    have h₁ := takagi_signed_pairs r (-1/(3*(P*2))+e) (by change -1/3 ≤ P*_; rw [eP]; nlinarith)
       (by change P*_ ≤ 2/3; rw [eP]; nlinarith)
    have h₀ := takagi_signed_pairs r (-1/(3*(P*2))) (by change -1/3 ≤ P*_; rw [zP]; norm_num)
       (by change P*_ ≤ 2/3; rw [zP]; norm_num)
    change P*_ = takagi (1/3+P*_)-2/3 at h₀ h₁
    rw [zP,show (1:ℝ)/3 + -1/6 = 1/6 by norm_num,takagi_step (1/6),tent_left (by norm_num) (by norm_num),
        show (2:ℝ)*(1/6)=1/3 by norm_num,takagi_third] at h₀
    rw [eP,show 1/3+(-1/6+P*e)=1/6+P*e by ring,takagi_step (1/6+P*e),
      tent_left (by nlinarith) (by nlinarith),show 2*(1/6+P*e)=1/3+2*(P*e) by ring] at h₁
    have ht := takagi_signed_tail s (2*(P*e)) (by change -7/48 ≤ S*_; nlinarith [mul_nonneg (show 0 ≤ S*P by positivity) he])
       (by change S*_ ≤ 7/48; linarith)
    unfold ndBase
    rw [ite_eq_right (by omega),hpow,add_assoc]
    change -1/3 ≤ S*(P*2)*_ ∧ _
    constructor
    · change -1/3 ≤ S*_ at ht
      have hnn : 0 ≤ 2*S*P*e := by positivity
      linear_combination ht - 2*S*h₁ + 2*S*h₀ + hnn
    · by_contra! hf
      nlinarith [mul_pos hp (sub_pos.mpr hf)]

theorem takagi_linear_prefix (h : ℕ) (x : ℝ) (lo : 0 ≤ x) (hi : 2^h*x ≤ 1) :
    (2:ℝ)^h*takagi x = (h:ℝ)*(2^h*x) + takagi (2^h*x) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ] at hi ⊢
    have hh : 0 ≤ 2^h*x := by positivity
    have hl := ih (by linarith)
    have he := takagi_step (2^h*x)
    rw [tent_left hh (by linarith)] at he
    rw [show (2:ℝ)^h*2*x=2*(2^h*x) by ring]
    push_cast
    linarith

def ndY (d s : ℕ) : ℕ := if d%2=0 then 2^s*(2^d+1) else 2^s*(2^d-1)

private theorem nd_coordinates (d s : ℕ) (hd : 1 ≤ d) :
    let P := (2:ℝ)^d
    let S := (2:ℝ)^s
    (ndY d s:ℝ) = 3*P*S*ndBase d ∧ 0 ≤ ndBase d ∧ ndBase d ≤ 5/12 := by
  have hp : (2:ℝ) ≤ 2^d := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  have hpn : 1 ≤ 2^d := Nat.one_le_two_pow
  by_cases hh : d%2=0
  · have h : (4:ℝ) ≤ 2^d := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ d by omega)
      norm_num at this; exact this
    simp only [ndY,ndBase,hh,ite_true]
    push_cast
    constructor
    · field_simp
    constructor
    · positivity
    · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith
  · simp only [ndY,ndBase,hh,ite_false,Nat.cast_mul,Nat.cast_sub hpn,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    constructor
    · field_simp; ring
    constructor
    · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; linarith
    · have : -1/(3*(2:ℝ)^d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      linarith

/-- Strong nondivisible-endpoint comparison obtained by cancelling pairs of opposite tent slopes. -/
theorem nd_gap (h d s : ℕ) (hd : 1 ≤ d) (hk : 3 ≤ h+d+s) :
    V (3*2^(h+d+s)) (ndY d s) - (1/2 + 1/(3*2^h:ℝ)) <
    V (3*2^(h+d+s)-1) (ndY d s) := by
  let T := (2:ℝ)^h
  let P := (2:ℝ)^d
  let S := (2:ℝ)^s
  let B := T*P*S
  let n := 3*B-1
  let a := ndBase d
  let y := (ndY d s:ℝ)
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hp : 0 < P := by dsimp [P]; positivity
  have hs : 0 < S := by dsimp [S]; positivity
  have hB : (2:ℝ)^(h+d+s) = B := by simp [B,T,S,P,pow_add]
  have h8 : 8 ≤ B := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    norm_num at this; simpa only [hB] using this
  have hn : 0 < n := by dsimp [n]; linarith
  obtain ⟨hy,ha₀,ha₁⟩ := nd_coordinates d s hd
  change y = 3*P*S*a at hy
  change 0 ≤ a at ha₀
  change a ≤ 5/12 at ha₁
  have hb' : T*y = 3*B*a := by rw [hy]; dsimp [B]; ring
  have hps : P*S ≤ B := by
    dsimp [B]; nlinarith [mul_nonneg (sub_nonneg.mpr hT) (mul_nonneg hp.le hs.le)]
  let e := a/n
  have he : 0 ≤ e := div_nonneg ha₀ hn.le
  have he' : S*P*e ≤ 7/48 := by
    change S*P*(a/n) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ hn]
    dsimp [n]
    nlinarith [mul_nonneg (mul_nonneg hs.le hp.le) (sub_nonneg.mpr ha₁)]
  have hc := takagi_nd_compare d s e he he'
  change -1/3 ≤ S*P*(takagi (a+e)-takagi a) ∧ takagi a ≤ 2/3 at hc
  have hN : 1 ≤ 3*2^(h+d+s) := Nat.succ_le_of_lt (by positivity)
  unfold V
  rw [Nat.cast_sub hN]
  push_cast
  rw [hB]
  change 3*B/2*takagi (y/(3*B)) - (1/2+1/(3*T)) < n/2*takagi (y/n)
  have hpos : 0 ≤ y := by dsimp [y]; positivity
  have ha : T*(y/(3*B)) = a := by rw [← mul_div_assoc, hb']; field_simp
  have hae : T*(y/n) = a+e := by
    rw [← mul_div_assoc,hb']; dsimp [e]
    rw [div_eq_iff hn.ne',add_mul,div_mul_cancel₀ _ hn.ne']; dsimp [n]; ring
  have hemax : e ≤ 7/48 := by
    have : 1 ≤ S*P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    nlinarith [mul_nonneg (sub_nonneg.mpr this) he]
  have hl := takagi_linear_prefix h (y/(3*B)) (by positivity) (by change T*_ ≤ 1; rw [ha]; linarith)
  have hr := takagi_linear_prefix h (y/n) (by positivity) (by change T*_ ≤ 1; rw [hae]; linarith)
  change T*_ = (h:ℝ)*(T*(y/(3*B))) + _ at hl
  change T*_ = (h:ℝ)*(T*(y/n)) + _ at hr
  rw [ha] at hl
  rw [hae] at hr
  have hprod : n*(a+e) = 3*B*a := by dsimp [e]; rw [mul_add,mul_div_cancel₀ _ hn.ne']; dsimp [n]; ring
  have hdiff : 2*T*(n/2*takagi (y/n)-3*B/2*takagi (y/(3*B))) =
      n*(takagi (a+e)-takagi a) - takagi a := by
    have hz : (3*B-n-1)*takagi a=0 := by dsimp [n]; ring
    linear_combination n*hr - 3*B*hl + (h:ℝ)*hprod - hz
  have hT' : T ≠ 0 := by linarith
  have hinv : T*(1/(3*T))=1/3 := by field_simp
  by_contra! hw
  have hmul := mul_nonneg (show 0 ≤ 2*T by linarith) (sub_nonneg.mpr hw)
  have hbad : n*(takagi (a+e)-takagi a) ≤ -T := by
    nlinarith [hc.2]
  have hneg : takagi (a+e)-takagi a < 0 := by
    by_contra! hh
    linarith [mul_nonneg hn.le hh]
  have hend : -T ≤ 3*B*(takagi (a+e)-takagi a) := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ 3*T by linarith) (sub_nonneg.mpr hc.1)]
  dsimp [n] at hbad
  linarith

theorem nd_left_of_three (k j s : ℕ) (hk : 3 ≤ k) (hj : j ≤ k) (hs : s < j) :
    V (3*2^k) (ndY (j-s) s)-1 < V (3*2^k-1) (ndY (j-s) s) := by
  have h := nd_gap (k-j) (j-s) s (by omega) (by omega)
  rw [show k-j+(j-s)+s=k by omega] at h
  have h₁ : (1:ℝ) ≤ 2^(k-j) := one_le_pow₀ (by norm_num)
  have h₂ : 1/(3*(2:ℝ)^(k-j)) ≤ 1/3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

theorem nd_right_of_three (k j s : ℕ) (ε : ℝ) (hk : 3 ≤ k) (hj : j < k) (hs : s < j)
    (he : 2^k*ε ≤ 19/48) :
    V (3*2^k) (ndY (j-s) s)+ε*ndY (j-s) s-1 < V (3*2^k-1) (ndY (j-s) s) := by
  have h := nd_gap (k-j) (j-s) s (by omega) (by omega)
  rw [show k-j+(j-s)+s=k by omega] at h
  have hT : (2:ℝ) ≤ 2^(k-j) := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k-j by omega)
  have hinv : 1/(3*(2:ℝ)^(k-j)) ≤ 1/6 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hh : ε*(ndY (j-s) s:ℝ) ≤ 1/4 := by
    obtain ⟨hy,ha,hu⟩ := nd_coordinates (j-s) s (by omega)
    have hj' : (2:ℝ)^(j-s)*2^s=2^j := by rw [← pow_add,show j-s+s=j by omega]
    have h₁ : (ndY (j-s) s:ℝ) ≤ 5/4*2^j := by
      rw [hy, mul_assoc 3, ← mul_assoc, show 3*(2:ℝ)^(j-s)*2^s = 3*2^j by linarith]
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 3*2^j) (sub_nonneg.mpr hu)]
    have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j+1 ≤ k by omega)
    rw [pow_succ] at h₂
    rcases le_total ε 0 with hε|hε
    · have := mul_nonpos_of_nonpos_of_nonneg hε (show 0 ≤ (ndY (j-s) s:ℝ) by positivity)
      linarith
    · nlinarith [mul_nonneg hε (sub_nonneg.mpr h₁), mul_nonneg hε (sub_nonneg.mpr h₂)]
  linarith

theorem nd_left (k j s : ℕ) (hk : 7 ≤ k) (hj : j ≤ k) (hs : s < j) :
    V (3*2^k) (ndY (j-s) s)-1 < V (3*2^k-1) (ndY (j-s) s) :=
  nd_left_of_three k j s (by omega) hj hs

theorem nd_right (k j s : ℕ) (ε : ℝ) (hk : 7 ≤ k) (hj : j < k) (hs : s < j)
    (he : 2^k*ε ≤ 19/48) :
    V (3*2^k) (ndY (j-s) s)+ε*ndY (j-s) s-1 < V (3*2^k-1) (ndY (j-s) s) :=
  nd_right_of_three k j s ε (by omega) hj hs he

end
end OddIntervalColoring




