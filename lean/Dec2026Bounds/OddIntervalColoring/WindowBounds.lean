import Dec2026Bounds.OddIntervalColoring.Offsets
import Dec2026Bounds.OddIntervalColoring.DyadicChain

namespace OddIntervalColoring

private theorem left_round {k x : ℕ} (E : FamilyPath k) (t : ℤ)
    (h : (t:ℝ)-2 < (E.left x:ℝ)) (hp : ((k:ℤ)+2)*x % 2 = t % 2) :
    t ≤ E.left x := by
  have h' : t-2 < E.left x := by exact_mod_cast h
  unfold EventPathData.left at *
  omega

private theorem right_round {k x : ℕ} (E : FamilyPath k) (t : ℤ) (hx : x ≤ familyN k)
    (h : (t:ℝ)-2 < (E.right x:ℝ)) (hp : ((k:ℤ)+2)*x % 2 = t % 2) :
    t ≤ E.right x := by
  have h' : t-2 < E.right x := by exact_mod_cast h
  have hr : E.right x = -(((k:ℤ)+2)*x) + 2*(E.C (familyN k)-E.C (familyN k-x)) := by
    unfold EventPathData.right EventPathData.left; push_cast [Nat.cast_sub hx]; ring
  rw [hr] at h' ⊢
  omega

private theorem endpoint_left {k K m x : ℕ} {a t : ℤ} (E : FamilyPath k)
    (hk : 2 ≤ k) (hK : 1 ≤ K) (hrep : 2^k = K*4^m)
    (hx : (x:ℤ) = ((2^k:ℕ):ℤ)+a) (hn : x ≤ familyN k)
    (ha : |3*a+1| ≤ 3*(K:ℤ)-1)
    (ht : (t:ℚ)-2 < 2*offsetBound K a)
    (hp : ((k:ℤ)+2)*x % 2 = t%2) :
    2*((2^k:ℕ):ℤ)+t ≤ E.left x := by
  apply left_round
  · have hh := fixed_offset_lower K m x a hK (by rw [hrep] at hx; push_cast at hx; exact hx) ha
    rw [← hrep] at hh
    have he : ((2^k:ℕ):ℝ) = (K:ℝ)*4^m := by exact_mod_cast hrep
    rw [← he] at hh
    have h := E.takagi_lower x hn
    have hh' := E.left_real x
    change (E.left x:ℝ)/2 = E.U x+E.eps*x at hh'
    change _ ≤ E.U x at h
    have heps : 0 ≤ E.eps := sub_nonneg.mpr E.orientation
    have ht' := Rat.cast_lt (K:=ℝ) |>.mpr ht
    push_cast at ht' ⊢
    push_cast at hh
    linarith [mul_nonneg heps (show (0:ℝ) ≤ x by positivity)]
  · omega

private theorem endpoint_right {k K m r x : ℕ} {a t : ℤ} (E : FamilyPath k)
    (hk : 2 ≤ k) (hK : 1 ≤ K) (hrep : 2^k = K*4^m)
    (hr : 2^k=2*r) (hx : (x:ℤ) = (r:ℤ)+a) (hx' : 2*x ≤ familyN k)
    (ha : |3*(2*a)+1| ≤ 3*(K:ℤ)-1) (g : ℚ) (hg : gap k < (g:ℝ))
    (ht : (t:ℚ)-2 < a + offsetBound K (2*a) - 2*g*(1/2 + max (a:ℚ) 0 / K))
    (hp : ((k:ℤ)+2)*x % 2 = (3*(r:ℤ)+t)%2) :
    3*(r:ℤ)+t ≤ E.right x := by
  have hpos := family_order k hk
  have hK' : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hB : 0 < (2:ℝ)^k := by positivity
  have hKle : K ≤ 2^k := by rw [hrep]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hKle' : (K:ℝ) ≤ 2^k := by exact_mod_cast hKle
  have hr' : (2:ℝ)^k = 2*r := by exact_mod_cast hr
  have hxR : (x:ℝ) = (r:ℝ)+a := by exact_mod_cast hx
  have hh := fixed_offset_lower K m (2*x) (2*a) hK (by
    have hrepr : ((2:ℤ)^k) = K*(4:ℤ)^m := by exact_mod_cast hrep
    have hrr : (2:ℤ)^k = 2*r := by exact_mod_cast hr
    push_cast
    linarith) ha
  rw [← hrep] at hh
  have he : (2:ℝ)^k = K*(4:ℝ)^m := by exact_mod_cast hrep
  rw [← he] at hh
  have hf := V_step (n:=familyN k) (x:=x) (by omega) hx'
  have hl := E.takagi_lower (familyN k-x) (Nat.sub_le ..)
  rw [V_reflect _ _ (by omega) (by omega)] at hl
  change _ ≤ E.U _ at hl
  have hw := E.right_real x (by omega) (by omega)
  change (E.right x:ℝ)/2 = _ at hw
  have hgap := eps_bound E hk
  have heps : 0 ≤ E.eps := sub_nonneg.mpr E.orientation
  have hmul : E.eps*(2:ℝ)^k ≤ g := by linarith
  have ha' : E.eps*(a:ℝ) ≤ (g:ℝ)*(max (a:ℝ) 0 / K) := by
    have h₁ : E.eps*(K:ℝ) ≤ g := (mul_le_mul_of_nonneg_left hKle' heps).trans hmul
    have h₂ : E.eps ≤ (g:ℝ)/K := (le_div_iff₀ hK').mpr h₁
    calc _ ≤ E.eps * max (a:ℝ) 0 := mul_le_mul_of_nonneg_left (le_max_left ..) heps
         _ ≤ ((g:ℝ)/K)* max (a:ℝ) 0 := mul_le_mul_of_nonneg_right h₂ (le_max_right ..)
         _ = _ := by ring
  have htilt : E.eps*(x:ℝ) ≤ (g:ℝ)*(1/2+max (a:ℝ) 0 / K) := by
    rw [hxR, mul_add]
    rw [hr'] at hmul
    linarith
  apply right_round E _ (by omega) _ hp
  have ht' := Rat.cast_lt (K:=ℝ) |>.mpr ht
  push_cast at hh ht' ⊢
  change (2:ℝ)^k + ((offsetBound K (2*a):ℚ):ℝ) ≤ V _ _ at hh
  linarith

/-- The only fixed offsets used for the exceptional steps and final window. -/
structure EndBounds {k : ℕ} (E : FamilyPath k) : Prop where
  three : 4*((2^k:ℕ):ℤ)-6 < E.left (2^k-3)+E.left (2^k+3)
  slopes : 2*((2^k:ℕ):ℤ)+3*((2^(k-1):ℕ):ℤ)-2 ≤ E.left (2^k-1)+E.right (2^(k-1)-1)
  exception : Even k →
    let r : ℕ := 2^(k-1)
    3*(r:ℤ)-2 ≤ E.right (r-1) ∧ 3*(r:ℤ) ≤ E.right (r+1) ∧
    3*(r:ℤ)+2 ≤ E.right (r+2) ∧ 3*(r:ℤ) ≤ E.right (r+3)

private theorem endBounds_even (m : ℕ) (E : FamilyPath (2*m+6)) : EndBounds E := by
  let k := 2*m+6
  let B : ℕ := 2^k
  let r : ℕ := 2^(k-1)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hrep : 2^k = 64*4^m := by
    dsimp [k]; rw [pow_add, pow_mul]; norm_num; ring
  have hr : 2^k = 2*r := by
    dsimp [r]
    conv_lhs => rw [show k=(k-1)+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  have hB : B = 64*4^m := hrep
  have hr' : r = 32*4^m := by omega
  have hn := family_order k hk
  change 2*B+2 ≤ familyN k at hn
  have hpow : 0 < (4:ℕ)^m := by positivity
  have hpar : ((k:ℤ)+2)%2 = 0 := by dsimp [k]; omega
  have hg : gap k < ((19/48:ℚ):ℝ) := by
    push_cast; exact family_gap k hk
  have hLm3 : 2*(B:ℤ)+(-4) ≤ E.left (B-3) := by
    apply endpoint_left (k:=k) (a:=(-3)) E hk (by decide : 1 ≤ 64) hrep (by change ((B-3:ℕ):ℤ) = _; change _ = (B:ℤ)+_; omega) (by omega)
      (by decide +kernel) (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hLp3 : 2*(B:ℤ)+(0) ≤ E.left (B+3) := by
    apply endpoint_left (k:=k) (a:=(3)) E hk (by decide : 1 ≤ 64) hrep (by change ((B+3:ℕ):ℤ) = _; change _ = (B:ℤ)+_; omega) (by omega)
      (by decide +kernel) (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hLm1 : 2*(B:ℤ)+(0) ≤ E.left (B-1) := by
    apply endpoint_left (k:=k) (a:=(-1)) E hk (by decide : 1 ≤ 64) hrep (by change ((B-1:ℕ):ℤ) = _; change _ = (B:ℤ)+_; omega) (by omega)
      (by decide +kernel) (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hRm1 : 3*(r:ℤ)+(-2) ≤ E.right (r-1) := by
    apply endpoint_right (k:=k) (a:=(-1)) E hk (by decide : 1 ≤ 64) hrep hr (by change ((r-1:ℕ):ℤ) = _; omega) (by change 2*(r-1) ≤ familyN k; omega)
      (by decide +kernel) (19/48) hg (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hRp1 : 3*(r:ℤ)+(0) ≤ E.right (r+1) := by
    apply endpoint_right (k:=k) (a:=(1)) E hk (by decide : 1 ≤ 64) hrep hr (by change ((r+1:ℕ):ℤ) = _; omega) (by change 2*(r+1) ≤ familyN k; omega)
      (by decide +kernel) (19/48) hg (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hRp2 : 3*(r:ℤ)+(2) ≤ E.right (r+2) := by
    apply endpoint_right (k:=k) (a:=(2)) E hk (by decide : 1 ≤ 64) hrep hr (by change ((r+2:ℕ):ℤ) = _; omega) (by change 2*(r+2) ≤ familyN k; omega)
      (by decide +kernel) (19/48) hg (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hRp3 : 3*(r:ℤ)+(0) ≤ E.right (r+3) := by
    apply endpoint_right (k:=k) (a:=(3)) E hk (by decide : 1 ≤ 64) hrep hr (by change ((r+3:ℕ):ℤ) = _; omega) (by change 2*(r+3) ≤ familyN k; omega)
      (by decide +kernel) (19/48) hg (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  constructor
  · change 4*(B:ℤ)-6 < E.left (B-3)+E.left (B+3); omega
  · change 2*(B:ℤ)+3*(r:ℤ)-2 ≤ E.left (B-1)+E.right (r-1); omega
  · intro _
    change 3*(r:ℤ)-2 ≤ E.right (r-1) ∧ 3*(r:ℤ) ≤ E.right (r+1) ∧ 3*(r:ℤ)+2 ≤ E.right (r+2) ∧ 3*(r:ℤ) ≤ E.right (r+3)
    exact ⟨by omega,by omega,by omega,by omega⟩

private theorem endBounds_odd (m : ℕ) (E : FamilyPath (2*m+7)) : EndBounds E := by
  let k := 2*m+7
  let B : ℕ := 2^k
  let r : ℕ := 2^(k-1)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hrep : 2^k = 128*4^m := by
    dsimp [k]; rw [pow_add, pow_mul]; norm_num; ring
  have hr : 2^k = 2*r := by
    dsimp [r]
    conv_lhs => rw [show k=(k-1)+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  have hB : B = 128*4^m := hrep
  have hr' : r = 64*4^m := by omega
  have hn := family_order k hk
  change 2*B+2 ≤ familyN k at hn
  have hpow : 0 < (4:ℕ)^m := by positivity
  have hpar : ((k:ℤ)+2)%2 = 1 := by dsimp [k]; omega
  have hg : gap k < ((3/8:ℚ):ℝ) := by
    have he : k=2*(m+3)+1 := by dsimp [k]; omega
    rw [he]; push_cast; exact gap_odd (m+3) (by omega)
  have hLm3 : 2*(B:ℤ)+(-3) ≤ E.left (B-3) := by
    apply endpoint_left (k:=k) (a:=(-3)) E hk (by decide : 1 ≤ 128) hrep (by change ((B-3:ℕ):ℤ) = _; change _ = (B:ℤ)+_; omega) (by omega)
      (by decide +kernel) (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hLp3 : 2*(B:ℤ)+(-1) ≤ E.left (B+3) := by
    apply endpoint_left (k:=k) (a:=(3)) E hk (by decide : 1 ≤ 128) hrep (by change ((B+3:ℕ):ℤ) = _; change _ = (B:ℤ)+_; omega) (by omega)
      (by decide +kernel) (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hLm1 : 2*(B:ℤ)+(-1) ≤ E.left (B-1) := by
    apply endpoint_left (k:=k) (a:=(-1)) E hk (by decide : 1 ≤ 128) hrep (by change ((B-1:ℕ):ℤ) = _; change _ = (B:ℤ)+_; omega) (by omega)
      (by decide +kernel) (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  have hRm1 : 3*(r:ℤ)+(-1) ≤ E.right (r-1) := by
    apply endpoint_right (k:=k) (a:=(-1)) E hk (by decide : 1 ≤ 128) hrep hr (by change ((r-1:ℕ):ℤ) = _; omega) (by change 2*(r-1) ≤ familyN k; omega)
      (by decide +kernel) (3/8) hg (by decide +kernel)
    rw [Int.mul_emod, hpar]
    omega
  constructor
  · change 4*(B:ℤ)-6 < E.left (B-3)+E.left (B+3); omega
  · change 2*(B:ℤ)+3*(r:ℤ)-2 ≤ E.left (B-1)+E.right (r-1); omega
  · rintro ⟨u,hu⟩; omega

theorem endBounds (k : ℕ) (hk : 7 ≤ k) (E : FamilyPath k) : EndBounds E := by
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · obtain ⟨m,hm⟩ : ∃ m, k=2*m+6 := ⟨(k-6)/2, by omega⟩
    subst k
    exact endBounds_even m E
  · obtain ⟨m,hm⟩ : ∃ m, k=2*m+7 := ⟨(k-7)/2, by omega⟩
    subst k
    exact endBounds_odd m E

end OddIntervalColoring



