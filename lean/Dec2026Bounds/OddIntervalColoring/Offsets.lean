import Dec2026Bounds.OddIntervalColoring.AnalyticBounds
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.LinearCombination

namespace OddIntervalColoring

/-- Rational finite Takagi sum at a rational control point. -/
def headQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | m+1, z => |z-(round z:ℤ)| + headQ m (2*z)/2

private theorem tent_lip (z w : ℝ) : tent z ≤ tent w + |w-z| := by
  calc tent z ≤ |z-(round w:ℤ)| := round_le _ _
       _ = |(w-(round w:ℤ))+(z-w)| := by ring_nf
       _ ≤ _ := by rw [abs_sub_comm w z]; exact abs_add_le _ _

theorem headQ_lower (m : ℕ) (z : ℚ) (w : ℝ) :
    (headQ m z:ℝ) - m*|w-z| ≤ takagi w := by
  induction m generalizing z w with
  | zero => simpa [headQ] using takagi_nonneg w
  | succ m ih =>
    have h := ih (2*z) (2*w)
    push_cast at h
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    have h' := tent_lip (z:ℝ) w
    unfold tent at h'
    rw [Rat.round_cast] at h'
    rw [headQ, takagi_step]
    push_cast
    unfold tent
    linarith

/-- Two summands cancel their dependence on the displacement around 1/3,
including displacements on either side of the center. -/
private theorem signed_pair (d : ℝ) (lo : -1/12 ≤ d) (hi : d ≤ 1/6) :
    takagi (1/3+d) = 1/2 + (1/4)*takagi (1/3+4*d) := by
  have h := takagi_split (1/3+d) 2
  norm_num [Finset.sum_range_succ] at h
  rw [tent_left (by linarith) (by linarith), tent_right (by linarith) (by linarith)] at h
  have he : 4*(1/3+d) = (1/3+4*d)+(1:ℤ) := by push_cast; ring
  rw [he, takagi_period] at h
  linarith

private theorem signed_pairs (m : ℕ) (d : ℝ)
    (lo : -1/3 ≤ 4^m*d) (hi : 4^m*d ≤ 2/3) :
    (4:ℝ)^m*(takagi (1/3+d)-2/3) = takagi (1/3+4^m*d)-2/3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at lo hi ⊢
    have h := signed_pair ((4:ℝ)^m*d) (by linarith) (by linarith)
    have h' := ih (by linarith) (by linarith)
    rw [show (4:ℝ)^m*4*d = 4*(4^m*d) by ring]
    linarith

/-- Lower bound for V_(3B-1)(B+a) - B at a fixed offset, when B=K·4^m.
The last 18 terms are controlled uniformly for the normalized period
p = 3K - 4^(-m) by expanding at the midpoint of its unit interval. -/
def offsetBound (K a : ℚ) : ℚ :=
  let l := 3*K-1
  let mid := 3*K-1/2
  let h := headQ 18 (1/3+(3*a+1)/(3*mid)) - 18* (|3*a+1|/(6*l*mid))
  min (l*(h/2-1/3)) ((3*K)*(h/2-1/3)) - 1/3

private theorem normalized_offset (K a : ℚ) (p : ℝ) (hk : 1 ≤ K)
    (hl : (3*K-1:ℚ) ≤ p) (hu : p ≤ (3*K:ℚ)) :
    (offsetBound K a : ℝ) ≤ p*(takagi (1/3+(3*(a:ℝ)+1)/(3*p))/2-1/3)-1/3 := by
  let l : ℝ := 3*(K:ℝ)-1
  let m : ℝ := 3*(K:ℝ)-1/2
  let A : ℝ := 3*(a:ℝ)+1
  let z : ℚ := 1/3+(3*a+1)/(3*(3*K-1/2))
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  push_cast at hl hu
  have hl' : 0 < l := by dsimp [l]; linarith
  have hm' : 0 < m := by dsimp [m]; linarith
  have hp : 0 < p := by dsimp [l] at hl'; linarith
  have hm : |m-p| ≤ 1/2 := by rw [abs_le]; dsimp [m]; constructor <;> linarith
  have hz : (z:ℝ) = 1/3+A/(3*m) := by dsimp [z,A,m]; push_cast; rfl
  have he : (1/3+A/(3*p))-(z:ℝ) = A*(m-p)/(3*p*m) := by
    rw [hz]; field_simp; ring
  have hd : |1/3+A/(3*p)-(z:ℝ)| ≤ |A|/(6*l*m) := by
    rw [he, abs_div, abs_mul A, abs_of_pos (by positivity : 0<3*p*m)]
    calc _ ≤ (|A| * (1/2))/(3*l*m) := by
                gcongr
         _ = _ := by ring
  have hh := headQ_lower 18 z (1/3+A/(3*p))
  let q := (headQ 18 z:ℝ)-18*(|A|/(6*l*m))
  have ht : q ≤ takagi (1/3+A/(3*p)) := by dsimp [q]; norm_num at hh; linarith
  have H : min (l*(q/2-1/3)) ((3*(K:ℝ))*(q/2-1/3)) ≤ p*(q/2-1/3) := by
    by_cases h : 0 ≤ q/2-1/3
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu (by linarith))
  unfold offsetBound
  push_cast
  change min (l*(q/2-1/3)) ((3*(K:ℝ))*(q/2-1/3))-1/3 ≤ _
  apply sub_le_sub_right
  exact H.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)

theorem fixed_offset_lower (K m x : ℕ) (a : ℤ) (hK : 1 ≤ K)
    (hx : (x:ℤ) = (K:ℤ)*4^m+a)
    (ha : |3*a+1| ≤ 3*(K:ℤ)-1) :
    (K:ℝ)*4^m+(offsetBound K a:ℝ) ≤ V (3*(K*4^m)-1) x := by
  let M : ℝ := 4^m
  let B : ℝ := K*M
  let n : ℝ := 3*B-1
  let p := n/M
  let A : ℝ := 3*(a:ℝ)+1
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM' : 0 < M := by linarith
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK' hM
  have hn : 0 < n := by dsimp [n]; linarith
  have hl : 3*(K:ℝ)-1 ≤ p := by
    dsimp [p,n,B]; rw [le_div_iff₀ hM']; linarith
  have hu : p ≤ 3*(K:ℝ) := by
    dsimp [p,n,B]; rw [div_le_iff₀ hM']; linarith
  have hp : 0 < p := by positivity
  have hA : |A| ≤ 3*(K:ℝ)-1 := by dsimp [A]; exact_mod_cast ha
  have harg : M*(A/(3*n)) = A/(3*p) := by dsimp [p]; field_simp
  have hlo : (-1:ℝ)/3 ≤ A/(3*p) := by rw [le_div_iff₀ (by positivity)]; have := (abs_le.mp hA).1; linarith
  have hhi : A/(3*p) ≤ 2/3 := by rw [div_le_iff₀ (by positivity)]; have := (abs_le.mp hA).2; linarith
  have h := signed_pairs m (A/(3*n)) (harg ▸ hlo) (harg ▸ hhi)
  change M*_ = takagi (1/3+M*(A/(3*n)))-2/3 at h
  rw [harg] at h
  have H := normalized_offset (K:ℚ) a p (by exact_mod_cast hK) (by push_cast; exact hl) (by push_cast; exact hu)
  have hx' : (x:ℝ) = B + a := by dsimp [B,M]; exact_mod_cast hx
  have he : (x:ℝ)/n = 1/3+A/(3*n) := by
    rw [hx']; field_simp [hn.ne']; dsimp [A,n]; ring
  have hcast : ((3*(K*4^m)-1:ℕ):ℝ) = n := by
    have hKp : 0 < K := by omega
    have hprod : 0 < 3*(K*4^m) := by positivity
    rw [Nat.cast_sub hprod]
    push_cast; rfl
  unfold V
  rw [hcast,he]
  change B+((offsetBound K a:ℚ):ℝ) ≤ _
  push_cast at H
  change ((offsetBound K a:ℚ):ℝ) ≤ p*(takagi (1/3+A/(3*p))/2-1/3)-1/3 at H
  have hnM : p*M = n := div_mul_cancel₀ _ hM'.ne'
  have e : n/2*takagi (1/3+A/(3*n))-B =
      p*(takagi (1/3+A/(3*p))/2-1/3)-1/3 := by
    have hbase : n/3-B+1/3=0 := by dsimp [n]; ring
    linear_combination (norm := ring_nf) (p/2)*h +
      (takagi (1/3+A/(3*n))/2-1/3)*(hnM.symm) + hbase
  linarith

end OddIntervalColoring


