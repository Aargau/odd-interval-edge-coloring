import Dec2026Bounds.OddIntervalColoring.Events

namespace OddIntervalColoring.EventPathData

variable {n k : ℕ} {P : ℕ → ℝ} (E : EventPathData n k P)

/-- Lin's inclusive window bound in the integer coordinates used by the branch
certificates. The window can be a singleton. -/
theorem windowC (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hy : y < n)
    (hover : y-x < E.b x+E.b y) :
    (2:ℤ)*(y-x+1:ℕ)-(min (n-1) (y-x+E.b x+E.b y-1):ℕ) ≤
      E.C (y+1)-E.C y-E.C x+E.C (x-1) := by
  have h := E.window x y hx hxy hy hover
  have ht := E.telescope x (y-x+1) hx (by omega)
  rw [show x+(y-x+1)=y+1 by omega, Nat.add_sub_cancel] at ht
  have hz : (∑ i ∈ Finset.range (y-x+1), (E.lam (x+i):ℤ)) ≤
      ((min (n-1) (y-x+E.b x+E.b y-1):ℕ):ℤ) := by exact_mod_cast h
  linarith

theorem curvature_upper (x : ℕ) (hx : 0 < x) (hn : x < n) :
    E.C (x-1)+E.C (x+1)-2*E.C x ≤ 2 := by
  rw [E.curvature _ hx hn]
  exact sub_le_self _ (by positivity)

end OddIntervalColoring.EventPathData
