import Dec2026Bounds.OddIntervalColoring.Certificate
import Dec2026Bounds.OddIntervalColoring.AnalyticBounds

namespace OddIntervalColoring

abbrev familyN (k : ℕ) := 3*2^k-1
abbrev FamilyPath (k : ℕ) := EventPathData (familyN k) k (V (familyN k))

theorem family_order (k : ℕ) (hk : 2 ≤ k) : 2*2^k+2 ≤ familyN k := by
  have h : (4:ℕ) ≤ 2^k := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk : 2^2 ≤ 2^k)
  unfold familyN
  omega

theorem family_gap (k : ℕ) (hk : 2 ≤ k) : gap k < 19/48 := by
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · have e : k = 2*(k/2) := by omega
    exact e ▸ gap_even (k/2) (by omega)
  · have e : k = 2*(k/2)+1 := by omega
    have := gap_odd (k/2) (by omega)
    rw [← e] at this
    linarith

theorem eps_bound {k : ℕ} (E : FamilyPath k) (hk : 2 ≤ k) : (2:ℝ)^k * E.eps ≤ gap k := by
  have h := gap_dyadic k 0 hk (by omega)
  rw [V_benchmark_dyadic k 0 (by omega)] at h
  simp at h
  have hn := family_order k hk
  have he := E.takagi_lower 1 (by omega)
  change V (familyN k) 1 ≤ E.U 1 at he
  unfold EventPathData.eps
  rw [← h]
  gcongr

theorem bench_height (k j : ℕ) (hj : j ≤ k) :
    2*V (3*2^k) (2^j) = (dyadicHeight k j:ℝ) := by
  rw [V_benchmark_dyadic k j hj]
  unfold dyadicHeight
  push_cast
  ring

theorem left_center_lower {k : ℕ} (E : FamilyPath k) (hk : 2 ≤ k) (j : ℕ) (hj : j ≤ k) :
    dyadicHeight k j ≤ E.left (2^j) := by
  have hs := family_order k hk
  have hpow : 2^j ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hj
  have h := E.takagi_lower (2^j) (by omega)
  have h₁ := gap_dyadic k j hk hj
  have h₂ := family_gap k hk
  have h₃ := bench_height k j hj
  have h₄ := E.left_real (2^j)
  have h₅ : 0 ≤ E.eps := sub_nonneg.mpr E.orientation
  have h₆ : (1:ℝ) ≤ 2^(k-j) := one_le_pow₀ (by norm_num)
  change V (familyN k) _ ≤ E.U _ at h
  change (E.left (2^j):ℝ)/2 = _ at h₄
  by_contra! hf
  have hi : E.left (2^j)+1 ≤ dyadicHeight k j := by omega
  have hreal : (E.left (2^j):ℝ)+1 ≤ (dyadicHeight k j:ℝ) := by exact_mod_cast hi
  have hh : 1/2 ≤ V (3*2^k) (2^j) - V (familyN k) (2^j) := by
    linarith [mul_nonneg h₅ (show (0:ℝ) ≤ ((2^j:ℕ):ℝ) by positivity)]
  have := mul_le_mul h₆ hh (by norm_num : (0:ℝ) ≤ 1/2) (by positivity : (0:ℝ) ≤ 2^(k-j))
  change _ ≤ (2:ℝ)^(k-j)*(V (3*2^k) (2^j)-V (3*2^k-1) (2^j)) at this
  linarith

theorem right_center_lower {k : ℕ} (E : FamilyPath k) (hk : 2 ≤ k) (j : ℕ) (hj : j < k) :
    dyadicHeight k j ≤ E.right (2^j) := by
  have hs := family_order k hk
  have hpow : 2^j ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hj.le
  have h := E.takagi_lower (familyN k-2^j) (Nat.sub_le ..)
  rw [V_reflect _ _ (by omega) (by omega)] at h
  change V (familyN k) _ ≤ E.U _ at h
  have h₁ := gap_dyadic k j hk hj.le
  have h₂ := family_gap k hk
  have h₃ := bench_height k j hj.le
  have h₄ := E.right_real (2^j) (by omega) (by omega)
  change (E.right (2^j):ℝ)/2 = _ at h₄
  have h₅ := eps_bound E hk
  have heq : (2:ℝ)^(k-j)*2^j = 2^k := by rw [← pow_add, Nat.sub_add_cancel hj.le]
  have h₆ : (2:ℝ) ≤ 2^(k-j) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k-j by omega)
  by_contra! hf
  have hi : E.right (2^j)+1 ≤ dyadicHeight k j := by omega
  have hreal : (E.right (2^j):ℝ)+1 ≤ (dyadicHeight k j:ℝ) := by exact_mod_cast hi
  push_cast at h₄
  have hh : 1/2 ≤ V (3*2^k) (2^j) - V (familyN k) (2^j) + E.eps*2^j := by linarith
  have hu := mul_le_mul h₆ hh (by norm_num : (0:ℝ) ≤ 1/2) (by positivity : (0:ℝ) ≤ 2^(k-j))
  rw [mul_add, mul_left_comm ((2:ℝ)^(k-j)) E.eps, heq, mul_comm E.eps] at hu
  linarith

/-- Once smaller steps have been excluded at a pinned center, capacity supplies
the next upper bound. The independently proved center lower bound pins it. -/
theorem ChainProfile.forced_chain {n : ℕ} (D : ChainProfile n) (k J : ℕ)
    (hsize : 2^J < n) (hfirst : D.f 1 = dyadicHeight k 0)
    (hl : ∀ j ≤ J, dyadicHeight k j ≤ D.f (2^j))
    (exclude : ∀ j ≤ J, D.f (2^j) = dyadicHeight k j →
      ∀ b, 0 < b → b < 2^j → D.b (2^j) ≠ b) :
    ∀ j ≤ J, D.f (2^j) = dyadicHeight k j ∧ D.b (2^j) = 2^j := by
  intro j hj
  have lim (t : ℕ) (ht : t ≤ J) : 2^t < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ht) hsize
  have force (t : ℕ) (ht : t ≤ J) (hf : D.f (2^t) = dyadicHeight k t) : D.b (2^t) = 2^t := by
    have hr := D.range_b (2^t) (by positivity) (lim _ ht)
    by_contra h
    exact exclude t ht hf _ hr.1 (by omega) rfl
  induction j with
  | zero => exact ⟨hfirst, force 0 hj hfirst⟩
  | succ j ih =>
    obtain ⟨hf,hb⟩ := ih (by omega)
    have hc := D.cap (2^j) (by positivity) (lim _ (by omega))
    rw [hb, Nat.sub_self, D.zero, hf,
      show 2^j+2^j = 2^(j+1) by rw [pow_succ]; omega] at hc
    have hlow := hl (j+1) hj
    have he : D.f (2^(j+1)) = dyadicHeight k (j+1) := by
      rw [dyadicHeight_succ] at hlow ⊢
      omega
    exact ⟨he,force _ hj he⟩

end OddIntervalColoring

