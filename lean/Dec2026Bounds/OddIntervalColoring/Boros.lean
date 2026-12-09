module
public import Dec2026Bounds.OddIntervalColoring.AnalyticBounds
public import Dec2026Bounds.OddIntervalColoring.BorosIdentity
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace OddIntervalColoring.Boros

/-- The slack in the Boros second-difference inequality at the dyadic center. -/
noncomputable def phi (k c : ℕ) : ℝ :=
  let B := 2^k
  let n := 3*B-1
  c - (2 * V n B - V n (B-c) - V n (B+c))

/-- Distance to a multiple of n, computed on nonnegative integers. -/
def distN (n z : ℕ) : ℕ := min (z % n) (n - z % n)

def gain (B c D : ℕ) : ℕ :=
  distN (3*B-1) (D*c) - distN (3*B-1) (D*B)

private def finiteScore (k c : ℕ) : ℚ :=
  let B := 2^k
  let n := 3*B-1
  let p := partialV n (B-c) 12 + partialV n (B+c) 12
  if c % 2 = 0 then c + p + 2*partialV n B 12 - 4*B
  else c + p - 2*B

private theorem base_scores : ∀ k : Fin 6, ∀ c : Fin 32,
    2 ≤ k.val → 5 ≤ c.val → c.val < 2^k.val → c.val ≠ 8 → c.val ≠ 16 →
    0 < finiteScore k c := by decide +kernel

theorem lemma23_base {k c : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 5)
    (hc : 5 ≤ c) (hc' : c < 2^k) (hpow : ∀ j : ℕ, c ≠ 2^j) :
    (if c % 2 = 0 then 4 else 2 : ℝ) *
      ((2:ℝ)^k - V (3*2^k-1) (2^k)) < phi k c := by
  have hb : 2^k ≤ 32 := by calc
    _ ≤ 2^5 := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk'
    _ = _ := by decide
  have hs := base_scores ⟨k, by omega⟩ ⟨c, by omega⟩ hk hc hc' (hpow 3) (hpow 4)
  change 0 < finiteScore k c at hs
  have hn : 0 < 3*2^k-1 := by have := Nat.two_pow_pos k; omega
  have h₁ := partialV_le (3*2^k-1) (2^k-c) 12 hn
  have h₂ := partialV_le (3*2^k-1) (2^k+c) 12 hn
  have h₃ := partialV_le (3*2^k-1) (2^k) 12 hn
  by_cases he : c % 2 = 0
  all_goals
    simp [finiteScore, phi, he] at hs ⊢
    have hs' := (Rat.cast_lt (K := ℝ)).mpr hs
    push_cast at hs'
    linarith

private theorem distN_shift (n z q t : ℕ) (h : z = q*n+t) (ht : t < n) :
    distN n z = min t (n-t) := by
  simp [distN, h, Nat.add_mod, Nat.mod_eq_of_lt ht]

private theorem center_residue {B D : ℕ} (hB : 0 < B) (hD : D ≤ 2*B)
    (hm : D % 3 = 1 ∨ D % 3 = 2) :
    3 * distN (3*B-1) (D*B) =
      if D%3=1 then min ((3*B-1)+D) (2*(3*B-1)-D) else (3*B-1)-D := by
  let q := D/3
  have hq : D = 3*q + D%3 := by dsimp [q]; omega
  have hn : 3*B-1+1 = 3*B := by omega
  rcases hm with hr | hr
  · have he : D*B = q*(3*B-1) + (B+q) := by
      calc D*B = (3*q+1)*B := by rw [← hr, ← hq]
           _ = q*((3*B-1)+1) + B := by rw [hn]; ring
           _ = _ := by ring
    rw [distN_shift _ _ _ _ he (by omega), ite_eq_left hr]
    omega
  · have he : D*B = q*(3*B-1) + (2*B+q) := by
      calc D*B = (3*q+2)*B := by rw [← hr, ← hq]
           _ = q*((3*B-1)+1) + 2*B := by rw [hn]; ring
           _ = _ := by ring
    by_cases heq : 2*B+q < 3*B-1
    · rw [distN_shift _ _ _ _ he heq, ite_eq_right (by omega)]
      omega
    · have hh : 2*B+q = 3*B-1 := by omega
      rw [he, hh]
      simp [distN, ite_eq_right (by omega : ¬ D % 3 = 1)]
      omega


/-- An integer certificate using scales R, 4R and 8R. -/
def threeMass (B c R : ℕ) : ℕ :=
  8*gain B c R + 2*gain B c (4*R) + gain B c (8*R)

private theorem gain_lower {B c D l u : ℕ}
    (hc : l ≤ 3*distN (3*B-1) (D*c)) (hb : 3*distN (3*B-1) (D*B) ≤ u) :
    l ≤ 3*gain B c D + u := by unfold gain; omega

/-- The first active scale. Q and R are powers of two with B=RQ,
and the noncentral cases are one or two lattice steps from an endpoint. -/
private theorem threeMass_large {B c R : ℕ} (hB : 64 ≤ B) (hR : 2 ≤ R)
    (hQ : 4*R = B ∨ 8*R ≤ B)
    (hm : R%3=1 ∨ R%3=2)
    (hRsize : R%3=1 → R=4 ∨ 16 ≤ R)
    (hU : B+R ≤ R*c ∧ R*c+R ≤ 2*B)
    (hGrid : R*c=B+R ∨ R*c+R=2*B ∨ (B+2*R ≤ R*c ∧ R*c+2*R ≤ 2*B))
    (hEven : c%2=0 → B+2*R ≤ R*c ∧ R*c+2*R ≤ 2*B)
    (hEvenGrid : c%2=0 → R*c+2*R=2*B ∨ R*c+3*R ≤ 2*B) :
    (if c%2=0 then 38 else 19)*8*R < 24 * threeMass B c R := by
  let U := R*c
  let N := 3*B-1
  have hC := center_residue (B := B) (D := R) (by omega) (by omega) hm
  have hC4 := center_residue (B := B) (D := 4*R) (by omega) (by omega) (by omega)
  have hC8 := center_residue (B := B) (D := 8*R) (by omega) (by omega) (by omega)
  have hD : distN N U = min U (N-U) :=
    distN_shift _ _ 0 _ (by simp) (by dsimp [N,U]; omega)
  have hG : 3*distN N U ≤ 3*gain B c R + 3*distN N (R*B) :=
    gain_lower (le_refl _) (le_refl _)
  have hG4 : 3*distN N (4*U) ≤ 3*gain B c (4*R) + 3*distN N ((4*R)*B) := by
    simpa only [U, mul_assoc] using
      (gain_lower (B:=B) (c:=c) (D:=4*R) (le_refl _) (le_refl _))
  have hG8 : 3*distN N (8*U) ≤ 3*gain B c (8*R) + 3*distN N ((8*R)*B) := by
    simpa only [U, mul_assoc] using
      (gain_lower (B:=B) (c:=c) (D:=8*R) (le_refl _) (le_refl _))
  simp only [show 3*B-1=N from rfl] at hC hC4 hC8
  change B+R ≤ U ∧ U+R ≤ 2*B at hU
  change U=B+R ∨ U+R=2*B ∨ (B+2*R ≤ U ∧ U+2*R ≤ 2*B) at hGrid
  change c%2=0 → B+2*R ≤ U ∧ U+2*R ≤ 2*B at hEven
  change c%2=0 → U+2*R=2*B ∨ U+3*R ≤ 2*B at hEvenGrid
  unfold threeMass
  have hN : N+1=3*B := by dsimp [N]; omega
  by_cases he : c%2=0
  · simp only [he, ite_true]
    obtain ⟨hu₁,hu₂⟩ := hEven he
    rcases hm with h | h
    · simp only [h, ite_true] at hC
      rcases hRsize h with hr | hr
      · subst R
        rcases hEvenGrid he with hx | hx
        · have hF : distN N (4*U) = min (4*U-2*N) (3*N-4*U) := by
            rw [distN_shift _ _ 2 (4*U-2*N) (by omega) (by omega)]
            congr 1; omega
          simp only [show (4*4)%3=1 by decide, ite_true] at hC4
          omega
        · omega
      · omega
    · simp only [show ¬ R%3=1 by omega, ite_false] at hC
      omega
  · simp only [he, ite_false]
    rcases hm with h | h
    · simp only [h, ite_true] at hC
      have h4 : (4*R)%3=1 := by omega
      have h8 : (8*R)%3≠1 := by omega
      simp only [h4, ite_true] at hC4
      simp only [h8, ite_false] at hC8
      rcases hGrid with hx | hx | hx
      · rcases hQ with hq | hq
        · have hF : distN N (8*U) = min (8*U-3*N) (4*N-8*U) := by
            rw [distN_shift _ _ 3 (8*U-3*N) (by omega) (by omega)]
            congr 1; omega
          omega
        · have hF : distN N (4*U) = min (4*U-N) (2*N-4*U) := by
            rw [distN_shift _ _ 1 (4*U-N) (by omega) (by omega)]
            congr 1; omega
          omega
      · rcases hQ with hq | hq
        · have hF : distN N (8*U) = min (8*U-4*N) (5*N-8*U) := by
            rw [distN_shift _ _ 4 (8*U-4*N) (by omega) (by omega)]
            congr 1; omega
          omega
        · have hF : distN N (4*U) = min (4*U-2*N) (3*N-4*U) := by
            rw [distN_shift _ _ 2 (4*U-2*N) (by omega) (by omega)]
            congr 1; omega
          omega
      · omega
    · simp only [show ¬ R%3=1 by omega, ite_false] at hC
      omega

private theorem pow_mod_three (r : ℕ) : 2^r%3=1 ∨ 2^r%3=2 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ, Nat.mul_mod]; omega

theorem three_scale_certificate {k c : ℕ} (hk : 6 ≤ k) (hc : 5 ≤ c)
    (hck : c < 2^k) (hpow : ∀ j : ℕ, c ≠ 2^j) :
    ∃ r : ℕ, (if c%2=0 then 38 else 19)*8*2^r < 24 * threeMass (2^k) c (2^r) := by
  let q := c.log2
  let r := k-q
  let Q := 2^q
  let R := 2^r
  have hqk : q < k := (Nat.log2_lt (by omega)).mpr hck
  have hq : 2 ≤ q := (Nat.le_log2 (by omega)).mpr (by omega)
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hB : R*Q = 2^k := by dsimp [R,Q]; rw [←pow_add]; congr 1; dsimp [r]; omega
  have hR : 2 ≤ R := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hr
  have hQpos : 4 ≤ Q := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hq
  have hQpar : Q%2=0 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hq
    simp [Q,ha,pow_add,Nat.mul_mod]
  have hlo : Q < c := lt_of_le_of_ne (Nat.log2_self_le (by omega)) (Ne.symm (hpow _))
  have hhi : c < 2*Q := by simpa [Q,q,pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=c))
  refine ⟨r, threeMass_large (B:=2^k) (c:=c) (R:=R) (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk) hR ?_ (pow_mod_three r) ?_ ?_ ?_ ?_ ?_⟩
  · by_cases h : q=2
    · left; have : Q=4 := by simp [Q,h]
      rw [← hB, this, Nat.mul_comm]
    · right
      have : 8 ≤ Q := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 3 ≤ q by omega)
      simpa [Nat.mul_comm, hB] using Nat.mul_le_mul_left R this
  · intro hm
    by_cases hl : r < 4
    · have : r=1 ∨ r=2 ∨ r=3 := by omega
      rcases this with h | h | h <;> first | (solve | left; norm_num [R,h]) | (exfalso; revert hm; norm_num [R,h])
    · right; exact Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 4 ≤ r by omega)
  · constructor
    · nlinarith [Nat.mul_le_mul_left R (show Q+1 ≤ c by omega)]
    · nlinarith [Nat.mul_le_mul_left R (show c+1 ≤ 2*Q by omega)]
  · by_cases hl : c = Q+1
    · left; rw [hl]; nlinarith
    by_cases hh : c+1 = 2*Q
    · right; left; nlinarith [congrArg (R*·) hh]
    right; right
    constructor
    · nlinarith [Nat.mul_le_mul_left R (show Q+2 ≤ c by omega)]
    · nlinarith [Nat.mul_le_mul_left R (show c+2 ≤ 2*Q by omega)]
  · intro he
    constructor
    · nlinarith [Nat.mul_le_mul_left R (show Q+2 ≤ c by omega)]
    · nlinarith [Nat.mul_le_mul_left R (show c+2 ≤ 2*Q by omega)]
  · intro he
    by_cases hh : c+2=2*Q
    · left; nlinarith [congrArg (R*·) hh]
    right; nlinarith [Nat.mul_le_mul_left R (show c+3 ≤ 2*Q by omega)]

private theorem scaled_excess (B c D : ℕ) (hb : 1≤B) :
    (gain B c D : ℝ) = (3*B-1:ℕ) *
      excess ((D:ℝ)*((B:ℝ)/(3*B-1:ℕ))) ((D:ℝ)*((c:ℝ)/(3*B-1:ℕ))) := by
  let n := 3*B-1
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have ht (a : ℕ) : tent ((D:ℝ)*((a:ℝ)/n)) = (distN n (D*a):ℝ)/n := by
    rw [←mul_div_assoc, ←Nat.cast_mul]
    exact abs_sub_round_div_natCast_eq
  change ((distN n (D*c)-distN n (D*B) : ℕ):ℝ) =
    (n:ℝ)*excess ((D:ℝ)*((B:ℝ)/n)) ((D:ℝ)*((c:ℝ)/n))
  unfold excess
  rw [ht, ht, ←sub_div, ←zero_div (n:ℝ), max_div_div_right hn.le, mul_div_cancel₀ _ hn.ne']
  by_cases h : distN n (D*B) ≤ distN n (D*c)
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · have he := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [he, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h))]

private theorem phi_remainder (k c : ℕ) (hc : c<2^k) :
    let B : ℕ := 2^k
    let n : ℕ := 3*B-1
    phi k c = (n:ℝ)/2*remainder ((B:ℝ)/n) ((c:ℝ)/n) := by
  let B := 2^k
  let n := 3*B-1
  let X := (B:ℝ)/n
  let H := (c:ℝ)/n
  have hB : 1≤B := Nat.two_pow_pos _
  have hcb : c≤B := hc.le
  have hN : 2*B≤n := by dsimp [n]; omega
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx : 0 ≤ X := by dsimp [X]; positivity
  have hh : 0 ≤ H := by dsimp [H]; positivity
  have hX : X ≤ 1/2 := (div_le_iff₀ hn).mpr (by exact_mod_cast (show (B:ℝ) ≤ 1/2*n by
    have := (show (2:ℝ)*B ≤ n by exact_mod_cast hN); linarith))
  have hHX : H ≤ X := div_le_div_of_nonneg_right (by exact_mod_cast hcb) hn.le
  change phi k c = (n:ℝ)/2*remainder X H
  unfold remainder excess
  rw [tent_left hx hX, tent_left hh (hHX.trans hX), max_eq_left (by linarith)]
  have h₁ : X-H=((B-c:ℕ):ℝ)/n := by rw [Nat.cast_sub hcb]; exact (sub_div ..).symm
  have h₂ : X+H=((B+c:ℕ):ℝ)/n := by push_cast; exact (add_div ..).symm
  rw [h₁,h₂]
  change (c:ℝ) - (2*((n:ℝ)/2*takagi X) - _*takagi _ - _*takagi _) = _
  dsimp only [H]; field_simp; ring

theorem mass_le_phi (k c r : ℕ) (hc : c < 2^k) :
    (threeMass (2^k) c (2^r) : ℝ) ≤ 8*(2:ℝ)^r*phi k c := by
  let B := 2^k
  let n := 3*B-1
  let X := (B:ℝ)/n
  let H := (c:ℝ)/n
  have hB : 1≤B := Nat.two_pow_pos _
  have hcb : c≤B := hc.le
  have hN : 2*B≤n := by dsimp [n]; omega
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hphi : phi k c = (n:ℝ)/2 * remainder X H := phi_remainder k c hc
  have hs := three_terms X H r
  have he (D : ℕ) : (gain B c D:ℝ) = (n:ℝ)*excess ((D:ℝ)*X) ((D:ℝ)*H) := scaled_excess B c D hB
  change ((threeMass B c (2^r):ℕ):ℝ) ≤ _
  unfold threeMass
  push_cast
  rw [he,he,he,hphi]
  push_cast
  simp only [mul_assoc] at hs ⊢
  nlinarith [mul_le_mul_of_nonneg_left hs hn.le]

/-- Lin's quantitative Boros identity at the dyadic center, with the
positive part evaluated by truncated subtraction of integer distances. -/
theorem phi_tsum (k c : ℕ) (hc : c < 2^k) :
    phi k c = ∑' t : ℕ, (1/2:ℝ)^t * (gain (2^k) c (2^t) : ℝ) := by
  let B := 2^k
  let n := 3*B-1
  have hr := phi_remainder k c hc
  change phi k c = (n:ℝ)/2 * remainder ((B:ℝ)/n) ((c:ℝ)/n) at hr
  rw [hr, remainder_tsum, ←mul_assoc]
  rw [show (n:ℝ)/2*2=n by ring, ←tsum_mul_left]
  apply tsum_congr
  intro t
  let e := excess ((2:ℝ)^t*((B:ℝ)/n)) ((2:ℝ)^t*((c:ℝ)/n))
  have he : (gain B c (2^t):ℝ) = (n:ℝ)*e := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using scaled_excess B c (2^t) (Nat.two_pow_pos k)
  change (n:ℝ)*((1/2:ℝ)^t*e) = (1/2:ℝ)^t*(gain B c (2^t):ℝ)
  rw [he]; ring

/-- Lemma 2.3 in both parities, for all exponents. -/
theorem lemma23 {k c : ℕ} (hk : 2≤k) (hc : 1≤c) (hcB : c < 2^k)
    (hp : ∀ j : ℕ, c ≠ 2^j) (hthree : c≠3) :
    (if c%2=0 then 4 else 2 : ℝ)*gap k < phi k c := by
  have h5 : 5≤c := by
    have h1 := hp 0; have h2 := hp 1; have h4 := hp 2
    norm_num at h1 h2 h4; omega
  by_cases hsmall : k≤5
  · exact lemma23_base hk hsmall h5 hcB hp
  obtain ⟨r, hr⟩ := three_scale_certificate (by omega) h5 hcB hp
  have hu := mass_le_phi k c r hcB
  have hg : gap k < 19/48 := by
    by_cases he : k%2=0
    · have h := gap_even (k/2) (by omega)
      rwa [show 2*(k/2)=k by omega] at h
    · have h := gap_odd (k/2) (by omega)
      rw [show 2*(k/2)+1=k by omega] at h
      linarith
  have hR : 0 < (2:ℝ)^r := by positivity
  by_cases he : c%2=0
  all_goals
    simp only [he, ite_true, ite_false] at hr ⊢
    have hrr := (Nat.cast_lt (α:=ℝ)).mpr hr
    push_cast at hrr
    nlinarith [mul_lt_mul_of_pos_right hg hR]

end OddIntervalColoring.Boros