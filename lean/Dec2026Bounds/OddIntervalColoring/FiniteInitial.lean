import Dec2026Bounds.OddIntervalColoring.FiniteChecks

namespace OddIntervalColoring

private def nums21 : Array ℕ := #[
  0,148,233,297,340,352,405,441,428,432,389,389,432,428,441,405,352,340,297,233,148]

private def nums45 : Array ℕ := #[
  0,12016,19937,25389,31684,35100,38493,43373,46988,49140,49725,48049,52416,56912,58081,
  61425,61216,58832,61425,60589,58500,55692,51053,51053,55692,58500,60589,61425,58832,
  61216,61425,58081,56912,52416,48049,49725,49140,46988,43373,38493,35100,31684,25389,19937,12016]

def value21 := tableValue nums21 63
def value45 := tableValue nums45 4095

theorem value21_exact (x : ℕ) : (value21 x : ℝ) = V 21 x :=
  tableValue_exact 21 63 nums21 (by decide +kernel) (by decide +kernel) (by decide +kernel) x

theorem value45_exact (x : ℕ) : (value45 x : ℝ) = V 45 x :=
  tableValue_exact 45 4095 nums45 (by decide +kernel) (by decide +kernel) (by decide +kernel) x

def tableCap (n x : ℕ) (H : ℤ) (v : ℕ → ℚ) : ℤ := ⌊(x:ℚ)*H/n - v x⌋

private theorem cap_of_lower {n k : ℕ} (E : EventPathData n k (V n))
    (v : ℕ → ℚ) (hv : ∀ x, (v x:ℝ) = V n x) (x : ℕ) (hx : x≤n) :
    E.C x ≤ tableCap n x (E.C n) v := by
  have h := E.takagi_lower x hx
  rw [←hv] at h
  unfold normalized at h
  unfold tableCap
  apply Int.le_floor.mpr
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  rw [mul_div_right_comm]
  linarith

private theorem slope_floor {n k : ℕ} {P : ℕ → ℝ} (E : EventPathData n k P) (i : ℕ) (hi : i<n) :
    (k:ℤ)+2-2*(n-1:ℤ) ≤ E.C (i+1)-E.C i := by
  have h := E.telescope (i+1) (n-(i+1)) (by omega) (by omega)
  rw [show i+1+(n-(i+1))=n by omega, E.total_deficit,
      show i+1-1=i by omega] at h
  have hsum : (0:ℤ) ≤ ∑ j ∈ Finset.range (n-(i+1)), (E.lam (i+1+j):ℤ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  omega

private theorem potential_floor {n k : ℕ} {P : ℕ → ℝ} (E : EventPathData n k P)
    (hw : (k:ℤ)+2 ≤ 2*(n-1:ℤ)) (x : ℕ) (hx : x≤n) :
    -(n-1:ℤ)*(2*(n-1:ℤ)-(k+2)) ≤ E.C x := by
  let w := 2*(n-1:ℤ)-(k+2)
  have hw' : 0 ≤ w := sub_nonneg.mpr hw
  by_cases hz : n=0
  · subst n; norm_num at hw; omega
  have hf (j : ℕ) (hj : j+1≤n) : -(j:ℤ)*w ≤ E.C (j+1) := by
    induction j with
    | zero => simp [E.C_one]
    | succ j ih =>
      have h := slope_floor E (j+1) (by omega)
      have hp := ih (by omega)
      have hw₁ : -w ≤ E.C (j+1+1)-E.C (j+1) := by dsimp [w]; linarith
      push_cast
      linarith
  change -(n-1:ℤ)*w ≤ E.C x
  cases x with
  | zero =>
    rw [E.C_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) hw'
  | succ j =>
    apply le_trans _ (hf j hx)
    exact mul_le_mul_of_nonneg_right (by omega) hw'

private theorem H_interval {n k : ℕ} (E : EventPathData n k (V n)) (hn : 1≤n) :
    (n:ℝ)*V n 1 ≤ E.C n ∧ (E.C n:ℝ) ≤ (n:ℝ)*((k:ℝ)+2)/2 := by
  have h := E.takagi_lower 1 hn
  have h' := E.orientation
  unfold normalized at h h'
  rw [E.C_one] at h h'
  simp only [Nat.cast_one,Int.cast_zero,sub_zero] at h h'
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [one_div_mul_eq_div] at h h'
  rw [le_div_iff₀ hn'] at h
  rw [div_le_iff₀ hn'] at h'
  constructor <;> linarith

theorem finite_H21 (E : EventPathData 21 3 (V 21)) : 50 ≤ E.C 21 ∧ E.C 21 ≤ 52 := by
  obtain ⟨hl,hu⟩ := H_interval E (by decide)
  rw [←value21_exact,show value21 1 = 148/63 by decide +kernel] at hl
  norm_num at hl hu
  have a : (49:ℤ) < E.C 21 := by exact_mod_cast (by linarith : (49:ℝ)<E.C 21)
  have b : E.C 21 < (53:ℤ) := by exact_mod_cast (by linarith : (E.C 21:ℝ)<53)
  omega

theorem finite_H45 (E : EventPathData 45 4 (V 45)) : 133 ≤ E.C 45 ∧ E.C 45 ≤ 135 := by
  obtain ⟨hl,hu⟩ := H_interval E (by decide)
  rw [←value45_exact,show value45 1 = 12016/4095 by decide +kernel] at hl
  norm_num at hl hu
  have a : (132:ℤ) < E.C 45 := by exact_mod_cast (by linarith : (132:ℝ)<E.C 45)
  have b : E.C 45 ≤ (135:ℤ) := by exact_mod_cast (by linarith : (E.C 45:ℝ)≤135)
  omega

theorem finite_bounds21 (E : EventPathData 21 3 (V 21)) (x : ℕ) (hx : x≤21) :
    -700 ≤ E.C x ∧ E.C x ≤ tableCap 21 x (E.C 21) value21 :=
  ⟨potential_floor E (by decide) x hx,cap_of_lower E value21 value21_exact x hx⟩

theorem finite_bounds45 (E : EventPathData 45 4 (V 45)) (x : ℕ) (hx : x≤45) :
    -3608 ≤ E.C x ∧ E.C x ≤ tableCap 45 x (E.C 45) value45 :=
  ⟨potential_floor E (by decide) x hx,cap_of_lower E value45 value45_exact x hx⟩

theorem finite_deficits : ⌈2*V 21 1⌉₊ = 5 ∧ ⌈2*V 45 1⌉₊ = 6 := by
  rw [←value21_exact,←value45_exact,show value21 1 = 148/63 by decide +kernel,
    show value45 1 = 12016/4095 by decide +kernel, Nat.ceil_eq_iff (by decide : 5 ≠ 0),
    Nat.ceil_eq_iff (by decide : 6 ≠ 0)]
  norm_num

end OddIntervalColoring


