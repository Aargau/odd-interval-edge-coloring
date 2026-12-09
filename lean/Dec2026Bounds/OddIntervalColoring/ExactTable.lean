import Dec2026Bounds.OddIntervalColoring.Potential
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

namespace OddIntervalColoring

theorem V_mod (n x : ℕ) (hn : 0 < n) : V n x = V n (x%n) := by
  have h : (x:ℝ) = (x%n:ℕ) + (n:ℝ)*(x/n:ℕ) := by exact_mod_cast (Nat.mod_add_div x n).symm
  have he : (x:ℝ)/n = (x%n:ℕ)/ (n:ℝ) + ((x/n:ℕ):ℤ) := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [Int.cast_natCast]
    field_simp
    linarith
  unfold V
  rw [he, takagi_period]

theorem V_residue_step (n x : ℕ) (hn : 0 < n) (hx : x < n) :
    2*V n x = (min x (n-x):ℕ) + V n ((2*x)%n) := by
  rw [← V_mod n (2*x) hn]
  have h := V_split n x 1 hn
  simp [partialV, Nat.mod_eq_of_lt hx] at h
  unfold V
  unfold V at h
  push_cast at h ⊢
  rw [mul_div_assoc]
  linear_combination (norm := ring_nf) 2*h

/-- A rational table satisfying the doubling equations is the exact Takagi
potential on the whole residue system, by contraction at a maximal error. -/
theorem exactTable_sound (n : ℕ) (hn : 0 < n) (v : ℕ → ℚ)
    (h : ∀ x : Fin n, 2*v x = (min x.val (n-x.val):ℕ) + v ((2*x.val)%n)) :
    ∀ x < n, (v x:ℝ) = V n x := by
  let err := fun x : ℕ => |(v x:ℝ)-V n x|
  obtain ⟨a,ha,hm⟩ := (Finset.range n).exists_max_image err ⟨0, Finset.mem_range.mpr hn⟩
  have ha' := Finset.mem_range.mp ha
  let b := (2*a)%n
  have hb : b < n := Nat.mod_lt _ hn
  have hmax := hm b (Finset.mem_range.mpr hb)
  have hh : 2*(v a:ℝ) = (min a (n-a):ℕ) + (v b:ℝ) := by
    exact_mod_cast h ⟨a,ha'⟩
  have hv := V_residue_step n a hn ha'
  have he : 2*((v a:ℝ)-V n a) = (v b:ℝ)-V n b := by dsimp [b] at *; linarith
  have hab := congrArg abs he
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hab
  change err b ≤ err a at hmax
  change 2*err a = err b at hab
  intro x hx
  have hm' := hm x (Finset.mem_range.mpr hx)
  have hz : err x = 0 := le_antisymm (by linarith) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

end OddIntervalColoring

