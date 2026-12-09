module
public import Mathlib.Tactic.LinearCombination
public import Dec2026Bounds.OddIntervalColoring.Potential

@[expose] public section
namespace OddIntervalColoring
noncomputable section

theorem tent_center (x : ℝ) (q : ℤ) (h₀ : -1/2 ≤ x-q) (h₁ : x-q ≤ 1/2) :
    tent x = |x-q| := by
  have h := tent_period (x-q) q
  rw [sub_add_cancel] at h
  rw [h]
  by_cases hn : 0 ≤ x-q
  · rw [abs_of_nonneg hn, tent_left hn h₁]
  · have hp : 0 ≤ -(x-q) := by linarith
    rw [← tent_neg, tent_left hp (by linarith), abs_of_neg (lt_of_not_ge hn)]

theorem takagi_lower_terms (x : ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range k, (1/2 : ℝ)^t * tent (2^t*x) ≤ takagi x := by
  rw [takagi_split x k]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (takagi_nonneg _))

/-- Four initial folds suffice on the full interval needed for the nondivisible tail. -/
theorem takagi_half_of_mem {x : ℝ} (lo : 3/16 ≤ x) (hi : x ≤ 1/2) :
    1/2 ≤ takagi x := by
  by_cases h : 1/4 ≤ x
  · have hl := takagi_lower_terms x 2
    simp [Finset.sum_range_succ] at hl
    rw [tent_left (by linarith) hi, tent_right (by linarith) (by linarith)] at hl
    linarith
  · have hl := takagi_lower_terms x 4
    norm_num [Finset.sum_range_succ] at hl
    rw [tent_left (by linarith) hi, tent_left (by linarith) (by linarith),
        tent_right (by linarith) (by linarith),
        tent_center (8*x) 2 (by push_cast; linarith) (by push_cast; linarith)] at hl
    norm_num at hl
    rw [abs_of_nonpos (by linarith)] at hl
    linarith

private theorem tent_at_pos {x : ℝ} (q : ℤ) (lo : 0 ≤ x-q) (hi : x-q ≤ 1/2) :
    tent x = x-q := (tent_center _ _ (by linarith) hi).trans (abs_of_nonneg lo)

private theorem tent_at_neg {x : ℝ} (q : ℤ) (lo : -1/2 ≤ x-q) (hi : x-q ≤ 0) :
    tent x = q-x := by rw [tent_center _ _ lo (by linarith), abs_of_nonpos hi]; ring

theorem takagi_five_eighths {x : ℝ} (lo : 3/8 ≤ x) (hi : x ≤ 9/20) :
    5/8 ≤ takagi x := by
  by_cases h : x ≤ 7/16
  · have hl := takagi_lower_terms x 4
    norm_num [Finset.sum_range_succ] at hl
    rw [tent_left (by linarith) (by linarith), tent_right (by linarith) (by linarith),
        tent_at_neg 2 (by push_cast; linarith) (by push_cast; linarith),
        tent_at_pos 3 (by push_cast; linarith) (by push_cast; linarith)] at hl
    push_cast at hl
    linarith
  · have hl := takagi_lower_terms x 6
    norm_num [Finset.sum_range_succ] at hl
    rw [tent_left (by linarith) (by linarith), tent_right (by linarith) (by linarith),
        tent_at_neg 2 (by push_cast; linarith) (by push_cast; linarith),
        tent_at_neg 4 (by push_cast; linarith) (by push_cast; linarith),
        tent_at_pos 7 (by push_cast; linarith) (by push_cast; linarith),
        tent_at_pos 14 (by push_cast; linarith) (by push_cast; linarith)] at hl
    push_cast at hl
    linarith

theorem takagi_fortyseven_over_seventytwo {x : ℝ} (lo : 7/18 ≤ x) (hi : x ≤ 9/23) :
    47/72 ≤ takagi x := by
  have hl := takagi_lower_terms x 6
  norm_num [Finset.sum_range_succ] at hl
  rw [tent_left (by linarith) (by linarith), tent_right (by linarith) (by linarith),
      tent_at_neg 2 (by push_cast; linarith) (by push_cast; linarith),
      tent_at_pos 3 (by push_cast; linarith) (by push_cast; linarith),
      tent_at_pos 6 (by push_cast; linarith) (by push_cast; linarith)] at hl
  by_cases h : 32*x ≤ 25/2
  · rw [tent_at_pos 12 (by push_cast; linarith) (by push_cast; linarith)] at hl
    push_cast at hl
    linarith
  · rw [tent_at_neg 13 (by push_cast; linarith) (by push_cast; linarith)] at hl
    push_cast at hl
    linarith

theorem takagi_third_pair {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 1/6) :
    takagi (1/3+d) = 1/2 + (1/4)*takagi (1/3+4*d) := by
  have hl := takagi_split (1/3+d) 2
  norm_num [Finset.sum_range_succ] at hl
  rw [tent_left (by linarith) (by linarith), tent_right (by linarith) (by linarith)] at hl
  have he : 4*(1/3+d) = (1/3+4*d)+(1:ℤ) := by push_cast; ring
  rw [he, takagi_period] at hl
  linarith

theorem takagi_third_pairs (r : ℕ) (d : ℝ) (lo : 0 ≤ d) (hi : 4^r*d ≤ 1/3) :
    (4:ℝ)^r * (takagi (1/3+d)-2/3) = takagi (1/3+4^r*d)-2/3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at hi ⊢
    have hh : 0 ≤ 4^r*d := by positivity
    have hh' : 4^r*d ≤ 1/6 := by linarith
    rw [show (4:ℝ)^r*4*d=4*(4^r*d) by ring]
    have h := takagi_third_pair hh hh'
    have h' := ih (by linarith)
    linarith

/-- The odd-order gap at the central dyadic argument. -/
def gap (k : ℕ) : ℝ := (2:ℝ)^k - V (3*2^k-1) (2^k)

private theorem gap_identity (k r : ℕ) (hr : (4:ℝ)^r ≤ 2^k) :
    let B := (2:ℝ)^k
    let n := 3*B-1
    let p := (4:ℝ)^r
    p*(gap k-1/3) = n/2*(2/3-takagi (1/3+p/(3*n))) := by
  dsimp only
  have hb : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hn : 0 < 3*(2:ℝ)^k-1 := by linarith
  have hN : 1 ≤ 3*2^k := Nat.succ_le_of_lt (by positivity)
  have h := takagi_third_pairs r (1/(3*(3*(2:ℝ)^k-1))) (by positivity) (by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith)
  rw [mul_one_div] at h
  unfold gap V
  rw [Nat.cast_sub hN]
  push_cast
  have he : (2:ℝ)^k/(3*2^k-1) = 1/3 + 1/(3*(3*2^k-1)) := by
    rw [div_eq_iff (ne_of_gt hn), add_mul, ← div_div, div_mul_cancel₀ _ (ne_of_gt hn)]; ring
  rw [he]
  linear_combination -((3*(2:ℝ)^k-1)/2)*h

theorem gap_even (r : ℕ) (hr : 1 ≤ r) : gap (2*r) < 19/48 := by
  by_cases hsmall : r = 1
  · subst r
    have h := partialV_le 11 4 16 (by decide)
    have hc : (4:ℚ)-19/48 < partialV 11 4 16 := by norm_num [partialV, Finset.sum_range_succ]
    have hc' : (4:ℝ)-19/48 < (partialV 11 4 16 : ℝ) := by have hh := (Rat.cast_lt (K := ℝ)).mpr hc; push_cast at hh; exact hh
    norm_num [gap] at *; linarith
  let B := (4:ℝ)^r
  have hpow : (2:ℝ)^(2*r) = B := by rw [pow_mul]; norm_num [B]
  have hb : 16 ≤ B := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (show 2 ≤ r by omega)
    norm_num at this; exact this
  have hn : 0 < 3*(3*B-1) := by linarith
  have h := gap_identity (2*r) r (by rw [hpow])
  change B * (gap (2*r)-1/3) = _ at h
  rw [hpow] at h
  have hlo : 3/8 ≤ 1/3+B/(3*(3*B-1)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hn]; linarith
  have hhi : 1/3+B/(3*(3*B-1)) ≤ 9/20 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    linarith
  have ht := takagi_five_eighths hlo hhi
  change B * (gap (2*r)-1/3) = (3*B-1)/2*(2/3-takagi (1/3+B/(3*(3*B-1)))) at h
  by_contra! hf
  nlinarith [mul_nonneg (show 0 ≤ 3*B-1 by linarith) (sub_nonneg.mpr ht),
    mul_nonneg (show 0 ≤ B by linarith) (sub_nonneg.mpr hf)]

theorem gap_odd (r : ℕ) (hr : 1 ≤ r) : gap (2*r+1) < 3/8 := by
  let P := (4:ℝ)^r
  have hpow : (2:ℝ)^(2*r+1) = 2*P := by rw [pow_succ, pow_mul]; norm_num [P]; ring
  have hp : 4 ≤ P := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) hr
    simpa [P] using this
  have hn : 0 < 3*(3*(2*P)-1) := by linarith
  have h := gap_identity (2*r+1) r (by rw [hpow]; change P ≤ 2*P; linarith)
  rw [hpow] at h
  change P * (gap (2*r+1)-1/3) = (3*(2*P)-1)/2*(2/3-takagi (1/3+P/(3*(3*(2*P)-1)))) at h
  have hlo : 7/18 ≤ 1/3+P/(3*(3*(2*P)-1)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hn]; linarith
  have hhi : 1/3+P/(3*(3*(2*P)-1)) ≤ 9/23 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hn]; linarith
  have ht := takagi_fortyseven_over_seventytwo hlo hhi
  by_contra! hf
  nlinarith [mul_nonneg (show 0 ≤ 3*(2*P)-1 by linarith) (sub_nonneg.mpr ht),
    mul_nonneg (show 0 ≤ P by linarith) (sub_nonneg.mpr hf)]

theorem V_scaled (m n x : ℕ) (hm : m ≠ 0) : V (m*n) (m*x) = m*V n x := by
  unfold V
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hm : (m:ℝ) ≠ 0)]
  ring

theorem V_reflect (n x : ℕ) (hn : n ≠ 0) (hx : x ≤ n) : V n (n-x) = V n x := by
  unfold V
  rw [Nat.cast_sub hx, sub_div, div_self (by exact_mod_cast hn : (n:ℝ) ≠ 0), takagi_reflect]

theorem V_benchmark_center (k : ℕ) : V (3*2^k) (2^k) = (2:ℝ)^k := by
  unfold V
  push_cast
  rw [show (2:ℝ)^k/(3*2^k) = 1/3 by field_simp, takagi_third]
  ring

theorem V_benchmark_next (k : ℕ) : V (3*2^k) (2^(k+1)) = (2:ℝ)^k := by
  have h := V_reflect (3*2^k) (2^k) (by positivity) (by omega)
  rw [show 3*2^k-2^k=2^(k+1) by rw [pow_succ]; omega, V_benchmark_center] at h
  exact h

theorem V_benchmark_dyadic (k j : ℕ) (hj : j ≤ k) :
    V (3*2^k) (2^j) = (2:ℝ)^j*((k:ℝ)+2-j)/2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d generalizing j with
  | zero => simp [V_benchmark_center]
  | succ d ih =>
    have he : j+(d+1)=j+1+d := by omega
    have h := ih (j+1) (by omega)
    rw [← he] at h
    have hl : 2*2^j ≤ 3*2^(j+(d+1)) := by
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ j+(d+1) by omega)
      omega
    rw [V_step (by positivity) hl, mul_comm 2 (2^j), ← pow_succ, h]
    push_cast
    rw [pow_succ]; ring

theorem gap_dyadic (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) :
    (2:ℝ)^(k-j)*(V (3*2^k) (2^j)-V (3*2^k-1) (2^j)) = gap k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d generalizing j with
  | zero => simp [gap, V_benchmark_center]
  | succ d ih =>
    have he : j+(d+1)=j+1+d := by omega
    have h := ih (j+1) (by omega)
    rw [← he] at h
    have hh : 0 < 2^j := by positivity
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ j+(d+1) by omega)
    have hl : 2*2^j ≤ 3*2^(j+(d+1))-1 := by omega
    rw [V_step (by positivity) (show 2*2^j ≤ 3*2^(j+(d+1)) by omega),
        V_step (show 0 < 3*2^(j+(d+1))-1 by omega) hl, mul_comm 2 (2^j), ← pow_succ]
    rw [show j+(d+1)-j = d+1 by omega, pow_succ]
    rw [show j+(d+1)-(j+1) = d by omega] at h
    linarith

end
end OddIntervalColoring





