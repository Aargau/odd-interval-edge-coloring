import Dec2026Bounds.OddIntervalColoring.DyadicChain
import Dec2026Bounds.OddIntervalColoring.Boros

namespace OddIntervalColoring

/-- Iterate the exact linear branch of Takagi up to scale 2^d. -/
private theorem V_dilation (n a d : ℕ) (hn : 0<n) (ha : 2^d*a≤n) :
    (2:ℝ)^d*V n a = V n (2^d*a) + (d:ℝ)/2 * (2:ℝ)^d * a := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have he : 2^d*(2*a)=2^(d+1)*a := by rw [pow_succ,mul_assoc]
    have hl : 2*a≤n := by
      have := Nat.mul_le_mul_right (2*a) (show 1≤2^d from Nat.two_pow_pos _)
      omega
    have h := ih (2*a) (by rwa [he])
    rw [he] at h
    rw [V_step hn hl,pow_succ]
    push_cast at h ⊢
    nlinarith

theorem boros_dilation (k j b : ℕ) (hj : j≤k) (hb : b<2^j) :
    Boros.phi k (2^(k-j)*b) = (2:ℝ)^(k-j) * ((b:ℝ) -
    (2*V (familyN k) (2^j) - V (familyN k) (2^j-b) - V (familyN k) (2^j+b))) := by
  let R := 2^(k-j)
  let S := 2^j
  let B := 2^k
  let n := familyN k
  have hRS : R*S=B := by dsimp [R,S,B]; rw [←pow_add,Nat.sub_add_cancel hj]
  have hB : 1≤B := Nat.two_pow_pos _
  have hN : 2*B≤n := by change _ ≤ 3*B-1; omega
  have hs : R*b≤B := by rw [←hRS]; exact Nat.mul_le_mul_left R hb.le
  have h₁ : R*(S-b)=B-R*b := by rw [Nat.mul_sub,hRS]
  have h₂ : R*(S+b)=B+R*b := by rw [Nat.mul_add,hRS]
  have hc := V_dilation n S (k-j) (by omega) (show R*S≤n by omega)
  have hm := V_dilation n (S-b) (k-j) (by omega) (show R*(S-b)≤n by omega)
  have hp := V_dilation n (S+b) (k-j) (by omega) (show R*(S+b)≤n by omega)
  change _ = V n (R*S)+_ at hc
  change _ = V n (R*(S-b))+_ at hm
  change _ = V n (R*(S+b))+_ at hp
  rw [hRS] at hc
  rw [h₁] at hm
  rw [h₂] at hp
  unfold Boros.phi
  change ((R*b:ℕ):ℝ) - (2*V n B - V n (B-R*b) - V n (B+R*b)) =
    (2:ℝ)^(k-j) * ((b:ℝ) - (2*V n S - V n (S-b) - V n (S+b)))
  rw [Nat.cast_mul]
  rw [show (R:ℝ)=(2:ℝ)^(k-j) by simp [R]]
  rw [Nat.cast_sub (show b≤S from hb.le)] at hm
  push_cast at hp
  linarith only [hc,hm,hp]


private theorem scaled_nonpower {b : ℕ} (hb : 0<b) (hp : ∀ i : ℕ, b≠2^i) (d m : ℕ) :
    2^d*b ≠ 2^m := by
  induction d generalizing m with
  | zero => simpa using hp m
  | succ d ih =>
    intro h
    cases m with
    | zero =>
      have hpos : 1 ≤ 2^d*b := Nat.mul_pos (Nat.two_pow_pos _) hb
      rw [pow_succ, pow_zero] at h; nlinarith
    | succ m =>
      apply ih m
      rw [pow_succ,pow_succ] at h
      nlinarith

private theorem phi_separates {k j b : ℕ} (hk : 2≤k) (hj : j≤k) (hb : 0<b)
    (hs : b<2^j) (hp : ∀ i : ℕ, b≠2^i) (h₃ : 2^(k-j)*b≠3) :
    (if (2^(k-j)*b)%2=0 then 4 else 2 : ℝ)*gap k < Boros.phi k (2^(k-j)*b) := by
  have hc : 2^(k-j)*b < 2^(k-j)*2^j := Nat.mul_lt_mul_of_pos_left hs (Nat.two_pow_pos _)
  rw [←pow_add,Nat.sub_add_cancel hj] at hc
  exact Boros.lemma23 hk (Nat.mul_pos (Nat.two_pow_pos _) hb) hc (scaled_nonpower hb hp _) h₃

private theorem left_site_bound {k : ℕ} (E : FamilyPath k) (x : ℕ) (hx : x≤familyN k) :
    2*V (familyN k) x ≤ (E.left x:ℝ) := by
  have h := E.takagi_lower x hx
  change V (familyN k) x ≤ E.U x at h
  have he : 0 ≤ E.eps := sub_nonneg.mpr E.orientation
  have hr := E.left_real x
  change (E.left x:ℝ)/2 = _ at hr
  linarith [mul_nonneg he (Nat.cast_nonneg (α:=ℝ) x)]

private theorem right_site_bound {k : ℕ} (E : FamilyPath k) (x : ℕ)
    (hn : 0<familyN k) (hx : x≤familyN k) :
    2*(V (familyN k) x - E.eps*x) ≤ (E.right x:ℝ) := by
  have h := E.takagi_lower (familyN k-x) (by omega)
  rw [V_reflect _ _ hn.ne' hx] at h
  change V (familyN k) x ≤ E.U _ at h
  have hr := E.right_real x hn hx
  change (E.right x:ℝ)/2 = _ at hr
  linarith

theorem left_nonpower_excluded {k j b : ℕ} (E : FamilyPath k) (hk : 2≤k) (hj : j≤k)
    (hb : 0<b) (hs : b<2^j) (hp : ∀ i : ℕ, b≠2^i) (h₃ : 2^(k-j)*b≠3)
    (hpin : E.left (2^j)=dyadicHeight k j) : E.b (2^j)≠b := by
  intro heq
  have horder := family_order k hk
  have hS : (2:ℕ)^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hj
  have hcap := E.left_capacity (2^j) (Nat.two_pow_pos _) (by omega)
  rw [heq,hpin] at hcap
  have hcap' : 2*(b:ℝ) ≤ 2*(dyadicHeight k j:ℝ) -
      E.left (2^j-b) - E.left (2^j+b) := by exact_mod_cast hcap
  have hminus := left_site_bound E (2^j-b) (by omega)
  have hplus := left_site_bound E (2^j+b) (by omega)
  have hloc : (b:ℝ) - (2*V (familyN k) (2^j) -
      V (familyN k) (2^j-b) - V (familyN k) (2^j+b)) ≤
      2*(V (3*2^k) (2^j) - V (familyN k) (2^j)) := by
    linarith [bench_height k j hj]
  have hu := mul_le_mul_of_nonneg_left hloc (by positivity : 0≤(2:ℝ)^(k-j))
  rw [←boros_dilation k j b hj hs, mul_left_comm, gap_dyadic k j hk hj] at hu
  have hlow := phi_separates hk hj hb hs hp h₃
  have he : 0≤E.eps := sub_nonneg.mpr E.orientation
  have hg := le_trans (mul_nonneg (by positivity : 0≤(2:ℝ)^k) he) (eps_bound E hk)
  split_ifs at hlow <;> linarith

theorem right_nonpower_excluded {k j b : ℕ} (E : FamilyPath k) (hk : 2≤k) (hj : j<k)
    (hb : 0<b) (hs : b<2^j) (hp : ∀ i : ℕ, b≠2^i)
    (hpin : E.right (2^j)=dyadicHeight k j) : E.b (familyN k-2^j)≠b := by
  intro heq
  have horder := family_order k hk
  have hS : (2:ℕ)^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hj.le
  have hcap := E.right_capacity (2^j) (Nat.two_pow_pos _) (by omega)
  dsimp only at hcap
  rw [heq,hpin] at hcap
  have hcap' : 2*(b:ℝ) ≤ 2*(dyadicHeight k j:ℝ) -
      E.right (2^j-b) - E.right (2^j+b) := by exact_mod_cast hcap
  have hminus := right_site_bound E (2^j-b) (by omega) (by omega)
  have hplus := right_site_bound E (2^j+b) (by omega) (by omega)
  push_cast [Nat.cast_sub hs.le] at hminus hplus
  have hloc : (b:ℝ) - (2*V (familyN k) (2^j) -
      V (familyN k) (2^j-b) - V (familyN k) (2^j+b)) ≤
      2*(V (3*2^k) (2^j) - V (familyN k) (2^j)) + 2*E.eps*2^j := by
    linarith [bench_height k j hj.le]
  have hu := mul_le_mul_of_nonneg_left hloc (by positivity : 0≤(2:ℝ)^(k-j))
  rw [←boros_dilation k j b hj.le hs, mul_add, mul_left_comm _ 2,
    gap_dyadic k j hk hj.le] at hu
  have hu' : (2:ℝ)^(k-j)*(2*E.eps*2^j) = 2*((2:ℝ)^k*E.eps) := by
    have h : (2:ℝ)^(k-j)*2^j=2^k := by rw [←pow_add,Nat.sub_add_cancel hj.le]
    rw [←h]
    ring
  rw [hu'] at hu
  have he : (2^(k-j)*b)%2=0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show k-j≠0 by omega)
    simp [hd,pow_succ,Nat.mul_mod]
  have hlow := phi_separates hk hj.le hb hs hp (show 2^(k-j)*b≠3 by omega)
  rw [ite_eq_left he] at hlow
  linarith [eps_bound E hk]

end OddIntervalColoring