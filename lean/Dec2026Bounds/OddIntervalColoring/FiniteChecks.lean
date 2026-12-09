import Dec2026Bounds.OddIntervalColoring.Certificate

namespace OddIntervalColoring

def tableValue (nums : Array ℕ) (den x : ℕ) : ℚ :=
  (nums[x % nums.size]?.getD 0 : ℕ) / (den:ℚ)

def TableEquations (n : ℕ) (v : ℕ → ℚ) : Prop :=
  ∀ x : Fin n, 2*v x = (min x.val (n-x.val):ℕ) + v ((2*x.val)%n)

instance (n : ℕ) (v : ℕ → ℚ) : Decidable (TableEquations n v) := by
  unfold TableEquations
  infer_instance

theorem tableValue_exact (n d : ℕ) (a : Array ℕ) (hn : 0 < n) (ha : a.size = n)
    (h : TableEquations n (tableValue a d)) (x : ℕ) :
    ((tableValue a d x : ℚ) : ℝ) = V n x := by
  rw [V_mod n x hn, ← exactTable_sound n hn _ h (x%n) (Nat.mod_lt _ hn)]
  unfold tableValue
  rw [ha, Nat.mod_mod]

def diffQ (v : ℕ → ℚ) (x b : ℕ) := 2*v x - v (x-b) - v (x+b)

/-- Numerical content of Lemmas 2.1–2.4 on a fixed size, including both
parities, both endpoints and the specified exceptional right comparison. -/
def FiniteComparisons (k : ℕ) (v w : ℕ → ℚ) : Prop :=
  let B : ℕ := 2^k
  let g := (B:ℚ)-v B
  let e := (((k:ℚ)+2)/2)-v 1
  let n := 3*B-1
  g < (if k%2=0 then 19/48 else 3/8) ∧
  v (2*B) = B-2*g ∧ v (B-1) = B-2*g ∧ e = g/B ∧
  (∀ x : Fin (3*B), (((k:ℚ)+2)*x/2 - w x).den = 1) ∧
  (∀ j : Fin (k+1), w (2^j.val) = (dyadicHeight k j : ℚ)/2 ∧
      v (2^j.val) = w (2^j.val)-(2^j.val:ℚ)*g/B) ∧
  (∀ c : Fin B, 0 < c.val → (∀ s : Fin k, c.val ≠ 2^s.val) →
    ((c.val%2 = 0 → (c.val:ℚ)-diffQ v B c > 4*g) ∧
     (c.val%2 = 1 → c.val ≠ 3 → (c.val:ℚ)-diffQ v B c > 2*g))) ∧
  (∀ j : Fin (k+1), ∀ s : Fin j.val,
    let x : ℕ := 2^j.val
    let b : ℕ := 2^s.val
    let p := if (x-b)%3=0 then x-b else x+b
    let q := if (x-b)%3=0 then x+b else x-b
    p%3=0 ∧ q%3≠0 ∧ diffQ w x b = b ∧ w p < v p ∧ w q-1 < v q ∧
     (j.val < k → w q-1 < v q-e*q ∧
        ((k%2 ≠ 0 ∨ j.val+1 ≠ k ∨ s.val ≠ 0) → w p < v p-e*p))) ∧
  w (2*B) = B ∧ n+1 = 3*B

set_option synthInstance.maxSize 16384 in
instance (k : ℕ) (v w : ℕ → ℚ) : Decidable (FiniteComparisons k v w) := by
  dsimp only [FiniteComparisons]
  infer_instance

end OddIntervalColoring



