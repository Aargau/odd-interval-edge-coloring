import Dec2026Bounds.OddIntervalColoring.Chains
import Dec2026Bounds.OddIntervalColoring.ExactTable
import Mathlib.Data.Rat.Floor

namespace OddIntervalColoring

/-- Round a lower bound to the lattice of doubled potential values. -/
def latticeLower (k x : ℕ) (q : ℚ) : ℤ :=
  ((k:ℤ)+2)*x - 2*⌊(((k:ℚ)+2)*x)/2-q⌋

theorem latticeLower_sound (k x : ℕ) (q : ℚ) (c : ℤ)
    (h : (q:ℝ) ≤ ((((k:ℤ)+2)*x-2*c:ℤ):ℝ)/2) :
    latticeLower k x q ≤ ((k:ℤ)+2)*x-2*c := by
  unfold latticeLower
  suffices hc : c ≤ ⌊((k:ℚ)+2)*x/2-q⌋ by omega
  rw [← Rat.floor_cast (α := ℝ), Int.le_floor]
  push_cast at h ⊢
  linarith

def lowerLeft (k : ℕ) (v : ℕ → ℚ) (x : ℕ) := latticeLower k x (v x)
def lowerRight (n k : ℕ) (v : ℕ → ℚ) (x : ℕ) :=
  latticeLower k x (v (n-x) - (((k:ℚ)+2)/2-v 1)*x)

theorem EventPathData.table_lowers {n k : ℕ} (E : EventPathData n k (V n))
    (hn : 1 < n) (v : ℕ → ℚ) (hv : ∀ x ≤ n, (v x:ℝ) = V n x) :
    (∀ x ≤ n, lowerLeft k v x ≤ E.left x) ∧
    (∀ x ≤ n, lowerRight n k v x ≤ E.right x) := by
  have he : 0 ≤ E.eps := sub_nonneg.mpr E.orientation
  have hem : E.eps ≤ ((k:ℝ)+2)/2 - (v 1:ℝ) := by
    rw [hv 1 (by omega)]; exact sub_le_sub_left (E.takagi_lower 1 (by omega)) _
  constructor
  · intro x hx
    apply latticeLower_sound
    change (v x:ℝ) ≤ E.Z x
    rw [hv x hx, E.left_real]
    exact (E.takagi_lower x hx).trans (le_add_of_nonneg_right (mul_nonneg he (by positivity)))
  · intro x hx
    have hr : E.right x = ((k:ℤ)+2)*x - 2*(((k:ℤ)+2)*x - E.C n + E.C (n-x)) := by
      unfold right left
      push_cast [Nat.cast_sub hx]
      ring
    unfold lowerRight
    rw [hr]
    apply latticeLower_sound
    rw [← hr]
    change _ ≤ E.W x
    rw [E.right_real _ (by omega) hx]
    push_cast
    rw [hv (n-x) (by omega)]
    exact sub_le_sub (E.takagi_lower (n-x) (by omega)) (mul_le_mul_of_nonneg_right hem (by positivity))

/-- Finite tests at the dyadic centers and smaller capacity steps. -/
def ChainChecks (k J : ℕ) (L : ℕ → ℤ) : Prop :=
  ∀ j : Fin (J+1), dyadicHeight k j ≤ L (2^j.val) ∧
    ∀ b : Fin (2^j.val), 0 < b.val → ExcludedByBounds L (2^j.val) b (dyadicHeight k j)

instance (k J : ℕ) (L : ℕ → ℤ) : Decidable (ChainChecks k J L) := by
  unfold ChainChecks
  infer_instance

theorem certified_chain {n : ℕ} (D : ChainProfile n) (k J : ℕ) (L : ℕ → ℤ)
    (h₁ : ∀ i ≤ n, L i ≤ D.f i) (hf : D.f 1 = dyadicHeight k 0)
    (hs : 2*2^J+2 ≤ n) (h : ChainChecks k J L) :
    D.f (2^J) = dyadicHeight k J ∧ D.b (2^J) = 2^J := by
  apply D.doubling k J L h₁ hf _ _ _ J le_rfl
  · intro j hj
    have hp : (2:ℕ)^j ≤ 2^J := Nat.pow_le_pow_right (by decide) hj
    omega
  · intro j hj
    exact (h ⟨j,by omega⟩).1
  · intro j hj b hb hlt
    exact (h ⟨j,by omega⟩).2 ⟨b,hlt⟩ hb

/-- Arithmetic sufficiency criterion for every family member. All tests refer
only to a rational table on integers, independently of the event path. -/
theorem obstruction_of_table (k : ℕ) (hk : 2 ≤ k) (v : ℕ → ℚ)
    (hv : ∀ x ≤ 3*2^k-1, (v x:ℝ) = V (3*2^k-1) x)
    (hl : ChainChecks k k (lowerLeft k v))
    (hr : ChainChecks k (k-1) (lowerRight (3*2^k-1) k v))
    (hs : dyadicHeight k k - lowerLeft k v (2^k-1) +
      (dyadicHeight k (k-1) - lowerRight (3*2^k-1) k v (2^(k-1)-1)) < 4)
    (E : EventPathData (3*2^k-1) k (V (3*2^k-1))) : False := by
  let r := 2^(k-1)
  have hh : 2^k = 2*r := by
    dsimp [r]; conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  have hp : 0 < r := by dsimp [r]; positivity
  have hpow : (4:ℕ) ≤ 2^k := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk : 2^2 ≤ 2^k)
  have hn : 1 < 3*2^k-1 := by omega
  obtain ⟨l₁,l₂⟩ := E.table_lowers hn v hv
  have hf : E.forward.f 1 = dyadicHeight k 0 := by
    simp [EventPathData.forward, EventPathData.left, E.C_one, dyadicHeight]
  have hb : E.backward.f 1 = dyadicHeight k 0 := by
    change E.right 1 = _
    unfold EventPathData.right EventPathData.left
    push_cast [Nat.cast_sub (show 1 ≤ 3*2^k-1 by omega)]
    have h := E.total_deficit
    simp [dyadicHeight]
    linear_combination 2*h
  obtain ⟨al,bl⟩ := certified_chain E.forward k k _ l₁ hf (by omega) hl
  obtain ⟨ar,br⟩ := certified_chain E.backward k (k-1) _ l₂ hb (by change 2*r+2 ≤ _; omega) hr
  change E.left (2^k) = _ at al
  change E.b (2^k) = _ at bl
  change E.right r = _ at ar
  change E.b (_-r) = r at br
  have w := E.window_slope r hp (by omega) (hh ▸ bl) br
  rw [← hh, al, ar] at w
  have := l₁ (2^k-1) (by omega)
  have := l₂ (r-1) (by omega)
  change dyadicHeight k k - _ + (dyadicHeight k (k-1) - lowerRight _ k v (r-1)) < 4 at hs
  omega

end OddIntervalColoring

