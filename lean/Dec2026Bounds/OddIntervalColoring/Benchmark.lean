module
public import Mathlib.Data.Nat.Prime.Basic
public import Dec2026Bounds.OddIntervalColoring.AnalyticBounds

@[expose] public section
namespace OddIntervalColoring
noncomputable section

/-- The numerator of the tent function with period n. -/
def residueDistance (n x : ℕ) : ℕ := min (x%n) (n-x%n)

theorem V_double_period (n x : ℕ) : V (2*n) x = (residueDistance (2*n) x:ℝ)/2 + V n x := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [V, residueDistance]
  unfold V
  rw [takagi_step, tent, abs_sub_round_div_natCast_eq]
  change _ * (((residueDistance (2*n) x:ℝ)/_) + _) = _
  push_cast
  have h : 2*((x:ℝ)/(2*n)) = x/n := by field_simp
  rw [h]
  field_simp

private theorem distance_lattice (m x : ℕ) (hm : 0 < m) : ∃ z : ℤ,
    (residueDistance (2*m) x : ℤ) = (x:ℤ) + 2*z := by
  let r := x%(2*m)
  let q := x/(2*m)
  have he : x = r+(2*m)*q := (Nat.mod_add_div _ _).symm
  have hr : r ≤ 2*m := (Nat.mod_lt _ (by positivity)).le
  have he' : (x:ℤ) = (r:ℤ)+2*(m:ℤ)*(q:ℤ) := by exact_mod_cast he
  change ∃ z : ℤ, ((min r (2*m-r):ℕ):ℤ) = (x:ℤ) + 2*z
  by_cases h : r ≤ 2*m-r
  · refine ⟨-((m:ℤ)*q), ?_⟩
    rw [min_eq_left h]; linarith
  · refine ⟨(m:ℤ) - r - (m:ℤ)*q, ?_⟩
    rw [min_eq_right (by omega), Nat.cast_sub hr]; push_cast; linarith

theorem V_benchmark_lattice (k x : ℕ) :
    ∃ z : ℤ, V (3*2^k) x = ((k:ℝ)+2)*x/2 + z := by
  induction k with
  | zero =>
    rw [V_benchmark_sum]; simp
    split_ifs
    · exact ⟨-(x:ℤ), by push_cast; ring⟩
    · exact ⟨1-(x:ℤ), by push_cast; ring⟩
  | succ k ih =>
    rw [show 3*2^(k+1) = 2*(3*2^k) by rw [pow_succ]; ring, V_double_period]
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := distance_lattice (3*2^k) x (by positivity)
    have hw' : (residueDistance (2*(3*2^k)) x : ℝ) = (x:ℝ) + 2*(w:ℝ) := by exact_mod_cast hw
    exact ⟨z+w, by rw [hz, hw']; push_cast; ring⟩

private theorem dist_shift (m x : ℕ) (hm : 0 < m) (hx : 0 < x) (hdiv : ¬m ∣ x) :
    2*residueDistance (2*m) x =
      residueDistance (2*m) (x-1) + residueDistance (2*m) (x+1) := by
  let r := x%(2*m)
  let q := x/(2*m)
  have he : x = (2*m)*q+r := (Nat.div_add_mod _ _).symm
  have hr : r < 2*m := Nat.mod_lt _ (by positivity)
  have hr₀ : r ≠ 0 := by
    intro h
    apply hdiv; exact ⟨2*q, by rw [he,h]; ring⟩
  have hrm : r ≠ m := by
    intro h; apply hdiv; exact ⟨2*q+1, by rw [he,h]; ring⟩
  have hminus : (x-1)%(2*m) = r-1 := by
    rw [show x-1 = (r-1)+(2*m)*q by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hplus : (x+1)%(2*m) = (r+1)%(2*m) := by
    rw [show x+1 = (r+1)+(2*m)*q by omega, Nat.add_mul_mod_self_left]
  change 2*min r (2*m-r) = _
  unfold residueDistance
  rw [hminus, hplus]
  rcases (show r+1=2*m ∨ r+1<2*m by omega) with h|h
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt h]; omega

private theorem power_not_three (j : ℕ) : ¬3 ∣ 2^j := by
  exact fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

private theorem V_benchmark_unit (k x : ℕ) (hx : 0 < x) (hd : ¬3 ∣ x) :
    2*V (3*2^k) x - V (3*2^k) (x-1) - V (3*2^k) (x+1) = 1 := by
  induction k with
  | zero =>
    rw [V_benchmark_sum,V_benchmark_sum,V_benchmark_sum]
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero,zero_add,ite_eq_right hd]
    split_ifs <;> norm_num <;> omega
  | succ k ih =>
    rw [show 3*2^(k+1) = 2*(3*2^k) by rw [pow_succ]; ring]
    simp only [V_double_period]
    have h := dist_shift (3*2^k) x (by positivity) hx (fun h => hd (dvd_trans (dvd_mul_right ..) h))
    have h' : (2:ℝ)*(residueDistance (2*(3*2^k)) x:ℝ) =
        (residueDistance (2*(3*2^k)) (x-1):ℝ) + (residueDistance (2*(3*2^k)) (x+1):ℝ) := by exact_mod_cast h
    linarith

theorem V_benchmark_second (k j s : ℕ) (hs : s < j) (hj : j ≤ k) :
    2*V (3*2^k) (2^j) - V (3*2^k) (2^j-2^s) - V (3*2^k) (2^j+2^s) = (2:ℝ)^s := by
  let d := j-s
  have hp : 2^j = 2^s*2^d := by rw [← pow_add, show s+d=j by dsimp [d]; omega]
  have hq : 3*2^k = 2^s*(3*2^(k-s)) := by
    rw [mul_left_comm, ← pow_add, show s+(k-s)=k by omega]
  rw [hq, hp, show 2^s*2^d-2^s=2^s*(2^d-1) by rw [Nat.mul_sub, Nat.mul_one],
    show 2^s*2^d+2^s=2^s*(2^d+1) by ring]
  simp only [V_scaled _ _ _ (by positivity : 2^s ≠ 0)]
  push_cast
  linear_combination (2:ℝ)^s * V_benchmark_unit (k-s) (2^d) (by positivity) (power_not_three d)

end
end OddIntervalColoring



