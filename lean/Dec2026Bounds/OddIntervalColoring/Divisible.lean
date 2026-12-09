import Dec2026Bounds.OddIntervalColoring.PartATail
import Dec2026Bounds.OddIntervalColoring.Endpoints
import Mathlib.Tactic.IntervalCases

namespace OddIntervalColoring

def divY (j s : ℕ) := if (j-s)%2=0 then 2^j-2^s else 2^j+2^s

/-- The chosen endpoints are exactly the divisible and nondivisible neighbours. -/
theorem neighbor_classes (j s : ℕ) (hs : s < j) :
    3 ∣ divY j s ∧ ¬ 3 ∣ ndY (j-s) s := by
  let m := (j-s)/2
  have hE := PartA.E_value m
  have hpow : ¬ 3 ∣ (2:ℕ)^s := by
    exact fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  rcases Nat.mod_two_eq_zero_or_one (j-s) with h|h
  · have he : j-s=2*m := by dsimp [m]; omega
    have hj : j=s+2*m := by omega
    rw [divY, ndY, if_pos h, if_pos h, he, hj, pow_add, ←hE]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    constructor
    · exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    · intro hc
      rcases Nat.prime_three.dvd_mul.mp hc with e|e
      · exact hpow e
      · omega
  · have he : j-s=2*m+1 := by dsimp [m]; omega
    have hj : j=s+(2*m+1) := by omega
    rw [divY, ndY, if_neg (show (j-s)%2 ≠ 0 by omega), if_neg (show (j-s)%2 ≠ 0 by omega),
      he, hj, pow_add 2 s, pow_succ 2 (2*m), ←hE]
    constructor
    · use 2^s*(2*PartA.E m+1); ring
    · intro hc
      rcases Nat.prime_three.dvd_mul.mp hc with e|e
      · exact hpow e
      · omega

private theorem div_small {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 6) (j s : ℕ)
    (hj : j ≤ k) (hs : s < j) (ε : ℝ)
    (he : ε ≤ ((k:ℝ)+2)/2-V (familyN k) 1)
    (hend : j=k → ε≤0) (hexc : k%2=0 → j+1=k → s=0 → ε≤0) :
    V (3*2^k) (divY j s)+ε*divY j s < V (familyN k) (divY j s) := by
  let y := divY j s
  have small (v w : ℕ → ℚ) (hv : ∀ x, (v x:ℝ)=V (familyN k) x)
      (hw : ∀ x, (w x:ℝ)=V (3*2^k) x)
      (tests : ∀ j : Fin (k+1), ∀ s : Fin j.val,
        let y := divY j s
        w y < v y ∧ (j.val < k → (k%2≠0 ∨ j.val+1≠k ∨ s.val≠0) →
          w y + (((k:ℚ)+2)/2-v 1)*y < v y)) :
      V (3*2^k) y+ε*y < V (familyN k) y := by
    obtain ⟨a,b⟩ := tests ⟨j,by omega⟩ ⟨s,hs⟩
    rw [← hv, ← hw]
    by_cases h : ε ≤ 0
    · have h' := (Rat.cast_lt (K:=ℝ)).mpr a
      change (w y:ℝ) < (v y:ℝ) at h'
      linarith [mul_nonpos_of_nonpos_of_nonneg h (show (0:ℝ) ≤ y by positivity)]
    · have hj' : j ≠ k := fun heq => h (hend heq)
      have hex : k%2≠0 ∨ j+1≠k ∨ s≠0 := by
        by_contra! hn; exact h (hexc hn.1 hn.2.1 hn.2.2)
      specialize b (show j<k by omega) hex
      have h' := (Rat.cast_lt (K:=ℝ)).mpr b
      change ((w y + (((k:ℚ)+2)/2-v 1)*y:ℚ):ℝ) < (v y:ℝ) at h'
      push_cast at h'
      rw [← hv] at he
      linarith [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ y by positivity)]
  interval_cases k
  · exact small value11 value12 value11_exact value12_exact (by decide +kernel)
  · exact small value23 value24 value23_exact value24_exact (by decide +kernel)
  · exact small value47 value48 value47_exact value48_exact (by decide +kernel)
  · exact small value95 value96 value95_exact value96_exact (by decide +kernel)
  · exact small value191 value192 value191_exact value192_exact (by decide +kernel)

theorem divisible_comparison (k j s : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) (hs : s < j) (ε : ℝ)
    (he : ε ≤ ((k:ℝ)+2)/2-V (familyN k) 1)
    (hend : j=k → ε≤0) (hexc : k%2=0 → j+1=k → s=0 → ε≤0) :
    V (3*2^k) (divY j s)+ε*divY j s < V (familyN k) (divY j s) := by
  by_cases hsmall : k ≤ 6
  · exact div_small hk hsmall j s hj hs ε he hend hexc
  have h := gap_dyadic k 0 hk (by omega)
  rw [V_benchmark_dyadic k 0 (by omega)] at h
  simp at h
  have heb : (2:ℝ)^k*ε ≤ gap k := by
    rw [←h]; gcongr
  have hmax : 6*2^k*ε ≤ 19/8 := by linarith [family_gap k hk]
  have hodd : Odd k → 6*2^k*ε ≤ 9/4 := by
    rintro ⟨r,hr⟩
    have hh := gap_odd r (by omega)
    rw [show 2*r+1=k by omega] at hh
    linarith
  rcases Nat.mod_two_eq_zero_or_one (j-s) with hpar|hpar
  · let m := (j-s)/2
    have hjs : s+2*m=j := by dsimp [m]; omega
    have hh := PartA.comparison_even k s m (by omega) (by dsimp [m]; omega) (by omega) ε
      hmax hodd (fun e => hend (by omega))
    dsimp only at hh
    rw [hjs] at hh
    simpa [divY,hpar,familyN] using hh
  · let m := (j-s)/2
    have hjs : s+(2*m+1)=j := by dsimp [m]; omega
    have hh := PartA.comparison_odd k s m (by omega) (by omega) ε hmax hodd
      (fun e => hend (by omega)) (fun hs' he' => hexc (by omega) (by omega) hs')
    dsimp only at hh
    rw [hjs] at hh
    simpa [divY,hpar,familyN] using hh

end OddIntervalColoring



