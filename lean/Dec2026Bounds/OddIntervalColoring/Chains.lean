import Dec2026Bounds.OddIntervalColoring.Events

namespace OddIntervalColoring

/-- One orientation of the event path, in doubled integer units. -/
structure ChainProfile (n : ℕ) where
  f : ℕ → ℤ
  b : ℕ → ℕ
  zero : f 0 = 0
  range_b : ∀ x, 0 < x → x < n → 1 ≤ b x ∧ b x ≤ x
  next_b : ∀ x, x+1 < n → b (x+1) ≤ b x+1
  cap : ∀ x, 0 < x → x < n → 2*(b x:ℤ) ≤ 2*f x-f (x-b x)-f (x+b x)

namespace EventPathData

variable {n k : ℕ} {P : ℕ → ℝ} (E : EventPathData n k P)

def forward : ChainProfile n where
  f := E.left
  b := E.b
  zero := by simp [left, E.C_zero]
  range_b x hx hn := ⟨(E.b_range x hx hn).1, (E.b_range x hx hn).2.1⟩
  next_b x hx := (E.b_lipschitz x (by omega)).1
  cap := E.left_capacity

def backward : ChainProfile n where
  f := E.right
  b := fun r => E.b (n-r)
  zero := by simp [right]
  range_b r hr hn := by
    have h := E.b_range (n-r) (by omega) (by omega)
    exact ⟨h.1, by omega⟩
  next_b r hr := by
    have h := E.b_lipschitz (n-(r+1)) (by omega)
    rw [show n-(r+1)+1 = n-r by omega] at h
    exact h.2
  cap := E.right_capacity

end EventPathData

/-- The predicted doubled height at the j-th dyadic center. -/
def dyadicHeight (k j : ℕ) : ℤ := (2:ℤ)^j * ((k:ℤ)+2-j)

theorem dyadicHeight_succ (k j : ℕ) :
    dyadicHeight k (j+1) = 2*dyadicHeight k j - 2*((2^j:ℕ):ℤ) := by
  simp [dyadicHeight, pow_succ]
  ring

/-- A test with integer lower bounds at neighboring sites. The second alternative
excludes a unit step by testing its only possible successors at the adjacent site. -/
def ExcludedByBounds (L : ℕ → ℤ) (x b : ℕ) (A : ℤ) : Prop :=
  2*A - L (x-b) - L (x+b) < 2*(b:ℤ) ∨
  (b = 1 ∧ ∀ d : Fin 2,
    2*(2*A-L (x-1)-2) - L ((x+1)-(d.val+1)) - L (x+1+(d.val+1)) < 2*((d.val+1:ℕ):ℤ))

instance (L : ℕ → ℤ) (x b : ℕ) (A : ℤ) : Decidable (ExcludedByBounds L x b A) := by
  unfold ExcludedByBounds
  infer_instance

theorem ChainProfile.exclude_step {n : ℕ} (D : ChainProfile n) {L : ℕ → ℤ}
    (hl : ∀ i, i ≤ n → L i ≤ D.f i) {x b : ℕ} {A : ℤ}
    (hx : 0 < x) (hupper : 2*x+2 ≤ n) (hb : b < x) (hf : D.f x ≤ A)
    (he : ExcludedByBounds L x b A) : D.b x ≠ b := by
  intro h
  have hc := D.cap x hx (by omega)
  rw [h] at hc
  rcases he with h₁ | ⟨rfl,h₂⟩
  · have := hl (x-b) (by omega)
    have := hl (x+b) (by omega)
    omega
  · have hbase := hl (x-1) (by omega)
    have hnext := D.next_b x (by omega)
    rw [h] at hnext
    have hpos := (D.range_b (x+1) (by omega) (by omega)).1
    let d : Fin 2 := ⟨D.b (x+1)-1, by omega⟩
    have hd : d.val+1 = D.b (x+1) := by dsimp [d]; omega
    specialize h₂ d
    rw [hd] at h₂
    have hnextcap := D.cap (x+1) (by omega) (by omega)
    have := hl ((x+1)-D.b (x+1)) (by omega)
    have := hl (x+1+D.b (x+1)) (by omega)
    omega

/-- The induction uses only numerical inequalities about a lower comparison
function. In particular no equality about a dyadic event height is assumed. -/
theorem ChainProfile.doubling {n : ℕ} (D : ChainProfile n) (k J : ℕ) (L : ℕ → ℤ)
    (hl : ∀ i, i ≤ n → L i ≤ D.f i)
    (hfirst : D.f 1 = dyadicHeight k 0)
    (hsize : ∀ j ≤ J, 2*2^j+2 ≤ n)
    (hbound : ∀ j ≤ J, dyadicHeight k j ≤ L (2^j))
    (htest : ∀ j ≤ J, ∀ b, 0 < b → b < 2^j → ExcludedByBounds L (2^j) b (dyadicHeight k j)) :
    ∀ j ≤ J, D.f (2^j) = dyadicHeight k j ∧ D.b (2^j) = 2^j := by
  intro j hj
  induction j with
  | zero =>
    simpa using And.intro hfirst (show D.b 1 = 1 from by
      have := D.range_b 1 (by decide) (by have := hsize 0 (by omega); norm_num at this; omega)
      omega)
  | succ j ih =>
    obtain ⟨hf,hb⟩ := ih (by omega)
    have hp : 0 < 2^j := by positivity
    have H := hsize j (by omega)
    have hcap := D.cap (2^j) hp (by omega)
    rw [hb, Nat.sub_self, D.zero, hf] at hcap
    have hs : 2^j+2^j = 2^(j+1) := by rw [pow_succ]; omega
    rw [hs] at hcap
    have hlim := hsize (j+1) hj
    have hlow := hl (2^(j+1)) (by omega)
    have hB := hbound (j+1) hj
    have hval : D.f (2^(j+1)) = dyadicHeight k (j+1) := by
      rw [dyadicHeight_succ] at hB ⊢
      omega
    refine ⟨hval, ?_⟩
    have hpos : 0 < 2^(j+1) := by positivity
    have hr := D.range_b (2^(j+1)) hpos (by omega)
    by_contra hne
    have hlt : D.b (2^(j+1)) < 2^(j+1) := by omega
    exact D.exclude_step hl hpos hlim hlt hval.le
      (htest (j+1) hj _ hr.1 hlt) rfl

end OddIntervalColoring
