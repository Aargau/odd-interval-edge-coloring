import Dec2026Bounds.OddIntervalColoring.BoundsFormula
import Dec2026Bounds.OddIntervalColoring.DyadicChain

namespace OddIntervalColoring

/-- The candidate span follows from the supplied unit-curvature and endpoint
data. The sum is the number of colors over all interior event coordinates. -/
theorem event_span (k : ℕ) (hk : 2 ≤ k) (E : FamilyPath k) :
    (∑ i ∈ Finset.range (familyN k-1), E.lam (1+i)) = spanBenchmark (familyN k) := by
  let n := familyN k
  have hi := family_order k hk
  have hn : 1 ≤ n := by dsimp [n]; omega
  have ht := E.telescope 1 (n-1) (by decide) (by change 1+(n-1) ≤ n; omega)
  rw [show 1+(n-1)=n by omega] at ht
  simp only [Nat.sub_self, E.C_zero, E.C_one, Int.sub_zero, Int.sub_self] at ht
  rw [E.total_deficit] at ht
  rw [← Nat.cast_sum] at ht
  rw [spanBenchmark_family k hk]
  change (∑ i ∈ Finset.range (n-1), E.lam (1+i)) = _
  have ho : n = 3*2^k-1 := rfl
  omega

/-- The ceiling definition of Lin's benchmark, with 2V_n(1) = n T(1/n). -/
noncomputable def takagiSpan (n : ℕ) := 2*n-2-⌈2*V n 1⌉₊

private theorem ceiling_check (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (lo : ((d-1:ℕ):ℚ) < 2*partialV n 1 12)
    (hi : 2*partialV n 1 12 + (n:ℚ)*(1/2)^12*(2/3) ≤ d) :
    ⌈2*V n 1⌉₊ = d := by
  have h := V_split n 1 12 hn
  have hl := partialV_le n 1 12 hn
  have ht := takagi_upper (2^12*((1:ℝ)/n))
  have a := (Rat.cast_lt (K:=ℝ)).mpr lo
  have b := (Rat.cast_le (K:=ℝ)).mpr hi
  push_cast at a b
  apply (Nat.ceil_eq_iff hd.ne').mpr
  constructor
  · linarith
  · have hprod := mul_le_mul_of_nonneg_left ht
        (by positivity : 0 ≤ (n:ℝ)/2*(1/2:ℝ)^12)
    norm_num at h hprod b
    linarith

/-- At all six witness orders the numeric span is also the benchmark defined
directly through the infinite real Takagi series. -/
theorem theorem2_takagi_span (n : ℕ) (hn : n=15 ∨ n=19 ∨ n=27 ∨ n=29 ∨ n=31 ∨ n=35) :
    ExistsValidIntervalColoring n (takagiSpan n) := by
  unfold takagiSpan
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [ceiling_check 15 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
    exact intervalColoring15
  · rw [ceiling_check 19 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
    exact intervalColoring19
  · rw [ceiling_check 27 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
    exact intervalColoring27
  · rw [ceiling_check 29 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
    exact intervalColoring29
  · rw [ceiling_check 31 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
    exact intervalColoring31
  · rw [ceiling_check 35 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
    exact intervalColoring35

theorem takagiSpan_family (k : ℕ) (hk : 2 ≤ k) :
    takagiSpan (familyN k) = spanBenchmark (familyN k) := by
  unfold takagiSpan
  rw [family_ceiling k hk, spanBenchmark_family k hk]
  unfold familyN
  omega

end OddIntervalColoring

