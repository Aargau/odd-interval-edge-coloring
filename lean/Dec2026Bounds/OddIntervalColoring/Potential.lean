module
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace OddIntervalColoring

noncomputable section

/-- The distance to the nearest integer, with ties immaterial. -/
def tent (x : ℝ) : ℝ := |x - (round x : ℤ)|

/-- The untruncated Takagi series. -/
def takagi (x : ℝ) : ℝ := ∑' t : ℕ, (1/2 : ℝ)^t * tent (2^t*x)

def V (n x : ℕ) : ℝ := (n : ℝ)/2 * takagi (x/n)

theorem tent_summable (x : ℝ) : Summable (fun t : ℕ => (1/2 : ℝ)^t * tent (2^t*x)) := by
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (abs_nonneg _))
  · intro t
    exact mul_le_of_le_one_right (by positivity) (le_trans (abs_sub_round _) (by norm_num))
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem takagi_split (x : ℝ) (k : ℕ) :
    takagi x = (∑ t ∈ Finset.range k, (1/2 : ℝ)^t * tent (2^t*x)) +
      (1/2 : ℝ)^k * takagi (2^k*x) := by
  unfold takagi
  rw [← tsum_mul_left]
  convert ((tent_summable x).sum_add_tsum_nat_add k).symm using 2
  apply tsum_congr
  intro t
  simp only [pow_add]
  ring_nf

theorem takagi_step (x : ℝ) : takagi x = tent x + (1/2)*takagi (2*x) := by
  simpa using takagi_split x 1

theorem takagi_nonneg (x : ℝ) : 0 ≤ takagi x :=
  tsum_nonneg (fun _ => mul_nonneg (by positivity) (abs_nonneg _))

theorem tent_period (x : ℝ) (a : ℤ) : tent (x + a) = tent x := by
  simp [tent, round_add_intCast]

theorem takagi_period (x : ℝ) (a : ℤ) : takagi (x + a) = takagi x := by
  apply tsum_congr
  intro t
  have h : (2:ℝ)^t*(x+a) = 2^t*x + ((2^t*a : ℤ) : ℝ) := by push_cast; ring
  rw [h, tent_period]

theorem tent_neg (x : ℝ) : tent (-x) = tent x := by
  apply le_antisymm
  · calc _ ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le _ _
         _ = tent x := by rw [tent, Int.cast_neg, ← abs_neg (x - _)]; congr 1; ring
  · calc _ ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le _ _
         _ = tent (-x) := by rw [tent, Int.cast_neg, ← abs_neg (-x - _)]; congr 1; ring

theorem takagi_neg (x : ℝ) : takagi (-x) = takagi x := by
  apply tsum_congr
  intro t
  rw [mul_neg, tent_neg]

theorem takagi_reflect (x : ℝ) : takagi (1-x) = takagi x := by
  convert (takagi_period (-x) 1).trans (takagi_neg x) using 2; push_cast; ring

theorem tent_left {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1/2) : tent x = x := by
  by_cases hx : x = 1/2
  · subst x
    norm_num [tent, round_eq_iff]
  have hz : round x = 0 := round_eq_zero_iff.mpr ⟨by linarith, lt_of_le_of_ne h₁ hx⟩
  simp [tent, hz, abs_of_nonneg h₀]

theorem tent_right {x : ℝ} (h₀ : 1/2 ≤ x) (h₁ : x ≤ 1) : tent x = 1-x := by
  have h : tent x = tent (-(1-x) + (1:ℤ)) := by congr 1; push_cast; ring
  rw [h, tent_period, tent_neg, tent_left (by linarith) (by linarith)]

theorem V_step {n x : ℕ} (hn : 0 < n) (hx : 2*x ≤ n) :
    V n x = (x:ℝ)/2 + V n (2*x)/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx' : (2:ℝ)*x ≤ n := by exact_mod_cast hx
  unfold V
  rw [takagi_step, tent_left (by positivity) (by apply (div_le_iff₀ hn').mpr; linarith)]
  push_cast
  rw [mul_div_assoc]
  field_simp

theorem takagi_third : takagi (1/3) = 2/3 := by
  have h := takagi_step (1/3)
  rw [tent_left (by norm_num) (by norm_num)] at h
  have h' : (2:ℝ)*(1/3) = 1-1/3 := by norm_num
  rw [h', takagi_reflect] at h
  linarith

theorem takagi_zero : takagi 0 = 0 := by simp [takagi, tent]

theorem takagi_nat_third (x : ℕ) :
    takagi ((x:ℝ)/3) = if 3 ∣ x then 0 else 2/3 := by
  have he : (x:ℝ)/3 = ((x%3 : ℕ):ℝ)/3 + ((x/3 : ℕ):ℝ) := by
    have h := Nat.mod_add_div x 3
    have h' : ((x%3 : ℕ):ℝ) + 3*((x/3:ℕ):ℝ) = x := by exact_mod_cast h
    linarith
  rw [he, ← Int.cast_natCast (x/3), takagi_period]
  have hb := Nat.mod_lt x (by decide : 0 < 3)
  split_ifs with hd
  · rw [Nat.mod_eq_zero_of_dvd hd]; simpa using takagi_zero
  have hh : x%3 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  rcases (show x%3=1 ∨ x%3=2 by omega) with h|h
  · rw [h]; simpa using takagi_third
  · rw [h]; norm_num
    convert (takagi_reflect (1/3)).trans takagi_third using 2; norm_num

theorem V_benchmark_sum (k x : ℕ) :
    V (3*2^k) x = (1/2 : ℝ) * ∑ t ∈ Finset.range k,
        (1/2:ℝ)^t * ((min ((2^t*x)%(3*2^k)) (3*2^k - (2^t*x)%(3*2^k)):ℕ):ℝ)
        + (if 3 ∣ x then 0 else 1) := by
  let N : ℕ := 3*2^k
  have hn : (N:ℝ) ≠ 0 := by dsimp [N]; positivity
  change (N:ℝ)/2 * takagi ((x:ℝ)/N) = _
  rw [takagi_split _ k, mul_add]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have he : (2:ℝ)^t*((x:ℝ)/N) = ((2^t*x:ℕ):ℝ)/N := by push_cast; ring
    rw [he, tent, abs_sub_round_div_natCast_eq]
    change _ = 1/2 * ((1/2:ℝ)^t * ((min ((2^t*x)%N) (N - (2^t*x)%N):ℕ):ℝ))
    field_simp
  · have he : (2:ℝ)^k*((x:ℝ)/N) = x/3 := by dsimp [N]; push_cast; field_simp
    rw [he, takagi_nat_third]
    dsimp [N]
    split_ifs <;> push_cast <;> simp; field_simp

/-- A rational, kernel-computable lower approximation at an integer argument. -/
def partialV (n x m : ℕ) : ℚ :=
  ∑ t ∈ Finset.range m, (1/2 : ℚ)^(t+1) * (min ((2^t*x)%n) (n-(2^t*x)%n) : ℕ)

theorem V_split (n x m : ℕ) (hn : 0 < n) :
    V n x = (partialV n x m : ℝ) + (n:ℝ)/2*(1/2:ℝ)^m * takagi (2^m*((x:ℝ)/n)) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold V
  rw [takagi_split _ m, mul_add, ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  unfold partialV
  push_cast
  apply Finset.sum_congr rfl
  intro t ht
  have he : (2:ℝ)^t*((x:ℝ)/n) = ((2^t*x:ℕ):ℝ)/n := by push_cast; ring
  rw [he, tent, abs_sub_round_div_natCast_eq, pow_succ]
  field_simp
  exact Nat.cast_min ..

theorem partialV_le (n x m : ℕ) (hn : 0 < n) : (partialV n x m : ℝ) ≤ V n x := by
  rw [V_split n x m hn]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (takagi_nonneg _))

end
end OddIntervalColoring





