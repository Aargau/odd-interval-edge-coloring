import Dec2026Bounds.OddIntervalColoring.Potential

namespace OddIntervalColoring

/-- Lin's normalized potential, and the deficit at the candidate span. -/
noncomputable def normalized (C : ℕ → ℤ) (n x : ℕ) : ℝ := (x : ℝ) / n * C n - C x

/-- Lin's event constraints after orienting the path so U(1) ≤ (k+2)/2.
The degree inequality is weakened only by replacing maximum degree by n-1. -/
structure EventPathData (n k : ℕ) (potential : ℕ → ℝ) where
  b : ℕ → ℕ
  C : ℕ → ℤ
  lam : ℕ → ℕ
  b_zero : b 0 = 0
  b_end : b n = 0
  b_range : ∀ x, 0 < x → x < n → 1 ≤ b x ∧ b x ≤ x ∧ b x ≤ n-x
  b_lipschitz : ∀ x, x < n → b (x+1) ≤ b x+1 ∧ b x ≤ b (x+1)+1
  C_zero : C 0 = 0
  C_one : C 1 = 0
  total_deficit : C n - C (n-1) = (k:ℤ)+2
  curvature : ∀ x, 0 < x → x < n → C (x-1) + C (x+1) - 2*C x = 2 - (lam x:ℤ)
  capacity : ∀ x, 0 < x → x < n → (b x : ℤ) ≤ C (x-b x) + C (x+b x) - 2*C x
  orientation : normalized C n 1 ≤ ((k:ℝ)+2)/2
  takagi_lower : ∀ x, x ≤ n → potential x ≤ normalized C n x
  window : ∀ x y, 0 < x → x ≤ y → y < n → y-x < b x+b y →
    (∑ i ∈ Finset.range (y-x+1), lam (x+i)) ≤ min (n-1) (y-x+b x+b y-1)

namespace EventPathData

variable {n k : ℕ} {P : ℕ → ℝ} (E : EventPathData n k P)

noncomputable def U (x : ℕ) : ℝ := normalized E.C n x
noncomputable def eps : ℝ := ((k:ℝ)+2)/2 - E.U 1
/-- Twice Z and twice W retain the half-integer lattice exactly. -/
def left (x : ℕ) : ℤ := ((k:ℤ)+2)*x - 2*E.C x
def right (r : ℕ) : ℤ := E.left (n-r) - E.left n
noncomputable def Z (x : ℕ) : ℝ := (E.left x:ℝ)/2
noncomputable def W (x : ℕ) : ℝ := (E.right x:ℝ)/2

theorem left_capacity (x : ℕ) (hx : 0 < x) (hn : x < n) :
    2*(E.b x:ℤ) ≤ 2*E.left x - E.left (x-E.b x) - E.left (x+E.b x) := by
  have hb := (E.b_range x hx hn).2.1
  have hc := E.capacity x hx hn
  unfold left
  push_cast [Nat.cast_sub hb]
  linarith

theorem right_capacity (r : ℕ) (hr : 0 < r) (hn : r < n) :
    let b := E.b (n-r)
    2*(b:ℤ) ≤ 2*E.right r - E.right (r-b) - E.right (r+b) := by
  dsimp only
  have h := E.left_capacity (n-r) (by omega) (by omega)
  have hb := E.b_range (n-r) (by omega) (by omega)
  have h₁ : n-(r-E.b (n-r)) = n-r+E.b (n-r) := by omega
  have h₂ : n-(r+E.b (n-r)) = n-r-E.b (n-r) := by omega
  unfold right
  rw [h₁,h₂]
  linarith

theorem left_real (x : ℕ) : E.Z x = E.U x + E.eps*x := by
  unfold Z left eps U normalized
  push_cast
  rw [E.C_one]
  push_cast
  ring

theorem right_real (r : ℕ) (hn : 0 < n) (hr : r ≤ n) :
    E.W r = E.U (n-r) - E.eps*r := by
  unfold W right left eps U normalized
  rw [E.C_one]
  push_cast [Nat.cast_sub hr]
  field_simp
  <;> ring

/-- Sum the unit second differences through the endpoints of an inclusive window. -/
theorem telescope (x m : ℕ) (hx : 0 < x) (hn : x+m ≤ n) :
    E.C (x+m) - E.C (x+m-1) - (E.C x - E.C (x-1)) =
      2*(m:ℤ) - ∑ i ∈ Finset.range m, (E.lam (x+i):ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (by omega)
    have hc := E.curvature (x+m) (by omega) (by omega)
    rw [Finset.sum_range_succ]
    have hidx : x+(m+1)-1 = x+m := by omega
    rw [hidx, ← Nat.add_assoc]
    push_cast
    linarith

/-- At a forced overlap the window inequality implies a doubled slope sum ≥ 4. -/
theorem window_slope (r : ℕ) (hr : 0 < r) (hn : n = 6*r-1)
    (hleft : E.b (2*r) = 2*r) (hright : E.b (n-r) = r) :
    4 ≤ E.left (2*r) - E.left (2*r-1) + (E.right r - E.right (r-1)) := by
  have hw := E.window (2*r) (n-r) (by omega) (by omega) (by omega)
    (by rw [hleft, hright]; omega)
  have hm : n-r-2*r+1 = 3*r := by omega
  rw [hm] at hw
  have hle := le_trans hw (min_le_left ..)
  have hz : (∑ i ∈ Finset.range (3*r), (E.lam (2*r+i):ℤ)) ≤ ((n-1:ℕ):ℤ) := by
    exact_mod_cast hle
  have ht := E.telescope (2*r) (3*r) (by omega) (by omega)
  have h₁ : n-r = 2*r+3*r-1 := by omega
  have h₂ : n-(r-1) = 2*r+3*r := by omega
  unfold right left
  rw [h₁, h₂]
  push_cast [Nat.cast_sub (show 1 ≤ 2*r+3*r by omega),
    Nat.cast_sub (show 1 ≤ 2*r by omega)]
  have h₃ : (n:ℤ) = 6*(r:ℤ)-1 := by omega
  have h₄ : ((n-1:ℕ):ℤ) = (n:ℤ)-1 := by omega
  push_cast at ht
  linarith

end EventPathData
end OddIntervalColoring
