module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace OddIntervalColoring.PartA

/-- Distance to the nearest multiple of the period on nonnegative integer inputs. -/
def distN (n x : ℕ) : ℕ := min (x % n) (n - x % n)

/-- The first k terms of the difference of the two scaled Takagi potentials. -/
noncomputable def H (k y : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k,
    ((distN (3 * 2^k - 1) (2^t*y) : ℝ) - distN (3*2^k) (2^t*y)) / 2^(t+1)

def digit (m : ℕ) : ℤ :=
  if m % 2 = 0 then ↑(m/2) else -((m/2 : ℕ) : ℤ) - 1

theorem lowHalf (N R q : ℕ) (h : 2*(R+q)+1 ≤ N) :
    ((min (R+q) (N-1-(R+q)):ℕ):ℤ) - (min R (N-R) : ℕ) = q := by
  have h1 : R+q ≤ N-1-(R+q) := by omega
  have h2 : R ≤ N-R := by omega
  exact_mod_cast (show ((min (R+q) (N-1-(R+q)) : ℕ):ℤ) - (min R (N-R) : ℕ) = q by
    rw [min_eq_left h1,min_eq_left h2]; omega)

theorem highHalf (N R q : ℕ) (h : N ≤ 2*R) (hu : R+q+1 < N) :
    ((min (R+q) (N-1-(R+q)):ℕ):ℤ) - (min R (N-R) : ℕ) = -(q:ℤ)-1 := by
  have h1 : N-1-(R+q) ≤ R+q := by omega
  have h2 : N-R ≤ R := by omega
  rw [min_eq_right h1,min_eq_right h2]; omega

private theorem term (a b l : ℕ) (ha : 0 < a) (hb : 0 < b) (hl : l < 2*a*b) :
    (distN (6*a*b-1) (3*a*l) : ℤ) - distN (6*a*b) (3*a*l) = digit (l/b) := by
  let q := l/b/2
  let p := l/b%2
  let r := l%b
  have hr : r < b := Nat.mod_lt _ hb
  have hlr : l = b*(2*q+p)+r := by
    dsimp [r,p,q]
    rw [Nat.div_add_mod (l/b) 2, Nat.div_add_mod]
  have hp : p < 2 := Nat.mod_lt _ (by decide)
  have hq : q < a := by
    dsimp [q]
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    nlinarith
  let N := 6*a*b
  let R := 3*a*(b*p+r)
  have hN : 1 ≤ N := by change 0 < 6*a*b; positivity
  have he : 3*a*l = R + N*q := by
    dsimp [R,N]
    calc
      _ = 3*a*(b*(2*q+p)+r) := congrArg _ hlr
      _ = _ := by ring
  have he' : 3*a*l = (R+q) + (N-1)*q := by
    have hn : N-1+1=N := by omega
    rw [he]
    nth_rw 1 [← hn]
    ring
  have hr1 : r+1 ≤ b := by omega
  have hprod := Nat.mul_le_mul_left (3*a) hr1
  have hN1 : N-1+1=N := by omega
  have hR0 : R+q+1 < N := by
    dsimp [R,N]
    rcases (show p=0 ∨ p=1 by omega) with h | h <;> rw [h] <;> simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] <;> nlinarith only [hprod,hq,ha,Nat.zero_le (a*b)]
  have hR : R+q < N-1 := by omega
  have hnR : R < N := lt_of_le_of_lt (Nat.le_add_right R (q+1)) (by simpa [Nat.add_assoc] using hR0)
  have eN : (3*a*l)%N=R := by rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hnR]
  have en : (3*a*l)%(N-1)=R+q := by rw [he', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
  change (min ((3*a*l)%(N-1)) ((N-1)-(3*a*l)%(N-1)) : ℕ) -
    (min ((3*a*l)%N) (N-(3*a*l)%N) : ℕ) = (if p=0 then (q:ℤ) else -(q:ℤ)-1)
  rw [eN,en]
  by_cases hp0 : p=0
  · have hhalf : 2*(R+q) ≤ N-1 := by
      suffices 2*(R+q)+1 ≤ N by omega
      dsimp [R,N]; rw [hp0]; simp only [Nat.mul_zero, Nat.zero_add]
      nlinarith only [hprod, hq,ha]
    rw [ite_eq_left hp0]
    exact lowHalf N R q (by exact Nat.le_trans (Nat.succ_le_succ hhalf) (by omega))
  · have hp1 : p=1 := by omega
    have hhalf : N ≤ 2*R := by dsimp [R,N]; rw [hp1]; simp; nlinarith
    rw [ite_eq_right hp0]
    exact highHalf N R q hhalf hR0

/-- Integer-weighted sum of signed binary quotient digits. -/
def F (k l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, (2:ℤ)^(i+1) * digit (l/2^i)

private theorem F_succ (k l : ℕ) :
    F (k+1) l = 2*F k (l/2) + 2*digit l := by
  unfold F
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, Nat.div_one, zero_add, pow_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.div_div_eq_div_mul, pow_succ 2 i, Nat.mul_comm (2^i) 2]
  ring

theorem F_even (k l : ℕ) :
    F (k+1) (2*l) = 2*F k l + 2*l := by
  rw [F_succ]; simp [digit]

theorem F_odd (k l : ℕ) :
    F (k+1) (2*l+1) = 2*F k l - 2*l - 2 := by
  rw [F_succ]
  have hh : (2*l+1)/2 = l := by omega
  have hm : (2*l+1)%2 = 1 := by omega
  simp [digit, hh, hm]; ring

private theorem F_zero (k : ℕ) : F k 0 = 0 := by
  simp [F,digit]

def E : ℕ → ℕ
  | 0 => 0
  | m+1 => 4*E m+1

theorem E_value (m : ℕ) : 3*E m+1=2^(2*m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega, pow_add, ← ih]
    simp only [E]; ring

theorem F_E (m excess : ℕ) : F (excess+2*m) (E m) = -2*E m := by
  induction m with
  | zero => simp [E,F_zero]
  | succ m ih =>
    rw [show excess+2*(m+1)=excess+2*m+1+1 by omega,
      E, show 4*E m+1=2*(2*E m)+1 by omega, F_odd, F_even, ih]
    push_cast; ring

theorem F_shift (s k l : ℕ) :
    F (k+s) (2^s*l) = (2:ℤ)^s*(F k l+s*l) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show k+(s+1)=k+s+1 by omega, pow_succ 2 s,
      show 2^s*2*l=2*(2^s*l) by ring, F_even, ih]
    push_cast; ring

theorem H_scaled (k l : ℕ) (hl : l < 2^k) :
    (2:ℝ)^(k+1) * H k (3*l) = F k l := by
  unfold H F
  rw [← Finset.sum_range_reflect (fun i => (2:ℤ)^(i+1)*digit (l/2^i)) k,
    Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  let i := k-1-t
  have hi : t+i+1=k := by dsimp [i]; omega
  have hB : (2:ℕ)^k = 2*2^t*2^i := by
    calc
      _ = (2:ℕ)^(t+i+1) := by rw [hi]
      _ = _ := by rw [pow_succ,pow_add]; ring
  have htN : 6*(2:ℕ)^t*2^i=3*2^k := by rw [hB]; ring
  have h := term (2^t) (2^i) l (by positivity) (by positivity) (by simpa [← hB] using hl)
  rw [htN, show 3*2^t*l=2^t*(3*l) by ring] at h
  have hr : (distN (3*2^k-1) (2^t*(3*l)) : ℝ) - distN (3*2^k) (2^t*(3*l)) =
      (digit (l/2^i) : ℝ) := by exact_mod_cast h
  rw [hr]
  change _ = ((↑((2:ℤ)^(i+1)*digit (l/2^i))) : ℝ)
  push_cast
  rw [show k+1=(t+1)+(i+1) by omega, pow_add]
  field_simp

/-- Divisible neighbour when the exponent gap is even. An arbitrary excess
of leading zero bits is allowed, including the endpoint j = k. -/
theorem head_even (k s m : ℕ) (hj : s+2*m ≤ k) :
    let y := 2^(s+2*m)-2^s
    H k y = ((s:ℝ)-2)*y / (6*2^k) := by
  dsimp only
  have hp : (2:ℕ)^(s+2*m) = 2^s*(3*E m+1) := by rw [pow_add,E_value]
  have hy : (2:ℕ)^(s+2*m)-2^s=3*(2^s*E m) := by
    rw [hp, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]; ring
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [hp] at hb
  have hpos : 0 < (2:ℕ)^s := by positivity
  have hl : 2^s*E m < 2^k := by nlinarith only [hb,hpos,Nat.zero_le (2^s*E m)]
  let r := k-(s+2*m)
  have hk : r+2*m+s=k := by dsimp [r]; omega
  have h := F_shift s (r+2*m) (E m)
  rw [hk,F_E] at h
  have hh := H_scaled k (2^s*E m) hl
  rw [h] at hh
  push_cast at hh
  rw [hy]
  push_cast
  apply (eq_div_iff (by positivity)).2
  rw [pow_succ] at hh
  linear_combination 3*hh

/-- Divisible neighbour when the exponent gap is odd. -/
theorem head_odd (k s m : ℕ) (hj : s+(2*m+1) ≤ k) :
    let y := 2^(s+(2*m+1))+2^s
    H k y = (((s:ℝ)-3)*y+3*(2:ℝ)^s) / (6*2^k) := by
  dsimp only
  have hp : (2:ℕ)^(s+(2*m+1)) = 2^s*((3*E m+1)*2) := by
    rw [pow_add, pow_succ 2 (2*m), E_value]
  have hy : (2:ℕ)^(s+(2*m+1))+2^s=3*(2^s*(2*E m+1)) := by rw [hp]; ring
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  rw [hp] at hb
  have hpos : 0 < (2:ℕ)^s := by positivity
  have hl : 2^s*(2*E m+1) < 2^k := by nlinarith only [hb,hpos,Nat.zero_le (2^s*E m)]
  let r := k-(s+(2*m+1))
  have hk : r+2*m+1+s=k := by dsimp [r]; omega
  have h := F_shift s (r+2*m+1) (2*E m+1)
  rw [hk,F_odd,F_E] at h
  have hh := H_scaled k (2^s*(2*E m+1)) hl
  rw [h] at hh
  push_cast at hh
  rw [hy]
  push_cast
  apply (eq_div_iff (by positivity)).2
  rw [pow_succ] at hh
  linear_combination 3*hh

#print axioms head_even
#print axioms head_odd
end OddIntervalColoring.PartA
