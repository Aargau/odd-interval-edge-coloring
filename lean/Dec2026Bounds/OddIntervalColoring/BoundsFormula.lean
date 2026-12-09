import Dec2026Bounds.OddIntervalColoring.WitnessExamples
import Dec2026Bounds.OddIntervalColoring.DyadicChain

namespace OddIntervalColoring

/-- The span corresponding to deficit k+2 on Lin's odd family. -/
theorem spanBenchmark_family (k : ℕ) (hk : 2 ≤ k) :
    spanBenchmark (3*2^k-1) = 6*2^k-k-6 := by
  have hB : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hle : Nat.clog 2 (3*2^k-1) ≤ k+2 :=
    Nat.clog_le_of_le_pow (by rw [pow_succ, pow_succ]; omega)
  have hlt : k+1 < Nat.clog 2 (3*2^k-1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by rw [pow_succ]; omega)
  have hq : Nat.clog 2 (3*2^k-1) = k+2 := by omega
  unfold spanBenchmark
  rw [hq]
  simp [show ¬(3*2^k < 3*2^k-1 ∧ 3*2^k-1 < 2^(k+2)) by omega]
  omega

private theorem tent_pair_upper (x : ℝ) : tent x + (1/2)*tent (2*x) ≤ 1/2 := by
  have h := abs_sub_round x
  unfold tent
  by_cases hpos : 0 ≤ x-round x
  · rw [abs_of_nonneg hpos] at h ⊢
    have hu := round_le (2*x) (2*round x+1)
    push_cast at hu
    rw [abs_of_nonpos (by linarith : 2*x-(2*(round x:ℝ)+1)≤0)] at hu
    linarith
  · rw [abs_of_neg (by linarith : x-round x<0)] at h ⊢
    have hu := round_le (2*x) (2*round x-1)
    push_cast at hu
    rw [abs_of_nonneg (by linarith : 0≤2*x-(2*(round x:ℝ)-1))] at hu
    linarith

theorem takagi_upper (x : ℝ) : takagi x ≤ 2/3 := by
  let f := fun t : ℕ => (1/2:ℝ)^t*tent (2^t*x)
  have h : Summable f := tent_summable x
  have he : Summable (fun t : ℕ => f (2*t)) := h.comp_injective (by intro i j h; change 2*i=2*j at h; omega)
  have ho : Summable (fun t : ℕ => f (2*t+1)) := h.comp_injective (by intro i j h; change 2*i+1=2*j+1 at h; omega)
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num : (1/4:ℝ)<1)
  change ∑' t, f t ≤ _
  rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
  calc
    _ ≤ ∑' t : ℕ, (1/4:ℝ)^t*(1/2) := by
      apply (he.add ho).tsum_le_tsum _ (hg.mul_right _)
      intro t
      dsimp [f]
      rw [pow_succ,pow_succ,show (2:ℝ)^(2*t)*2*x=2*(2^(2*t)*x) by ring]
      have hpow : (1/2:ℝ)^(2*t)=(1/4:ℝ)^t := by rw [pow_mul]; norm_num
      rw [hpow]
      have ht := tent_pair_upper ((2:ℝ)^(2*t)*x)
      nlinarith [mul_nonneg (by positivity : 0 ≤ (1/4:ℝ)^t) (sub_nonneg.mpr ht)]
    _ = 2/3 := by rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Ceiling-based version of the family deficit; 2 V_n(1) is n times the Takagi value. -/
theorem family_ceiling (k : ℕ) (hk : 2 ≤ k) :
    ⌈2*V (familyN k) 1⌉₊ = k+2 := by
  have hg := gap_dyadic k 0 hk (by omega)
  rw [V_benchmark_dyadic k 0 (by omega)] at hg
  simp at hg
  have hpos : (0:ℝ) < 2^k := by positivity
  have hb : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hu : 0 ≤ gap k := by
    unfold gap V
    have hN : 1 ≤ 3*(2:ℕ)^k := Nat.succ_le_of_lt (by positivity)
    rw [Nat.cast_sub hN]; push_cast
    have ht := takagi_upper ((2:ℝ)^k/(3*2^k-1))
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 3*2^k-1 by linarith) (sub_nonneg.mpr ht)]
  have he := family_gap k hk
  change (2:ℝ)^k*(((k:ℝ)+2)/2-V (familyN k) 1) = gap k at hg
  apply (Nat.ceil_eq_iff (by omega)).mpr
  rw [show k+2-1=k+1 by omega]
  push_cast
  constructor
  · by_contra! hh
    nlinarith [mul_nonneg hpos.le (show 0 ≤ ((k:ℝ)+1)-2*V (familyN k) 1 by linarith)]
  · by_contra! hh
    nlinarith [mul_pos hpos (sub_pos.mpr hh)]

end OddIntervalColoring





