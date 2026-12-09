module
public import Dec2026Bounds.OddIntervalColoring.Potential
public import Mathlib.Tactic.SplitIfs

@[expose] public section
namespace OddIntervalColoring.Boros

noncomputable section
open Filter Topology

private def localBalance (x h : ℝ) : ℝ :=
  tent (x-h)+tent (x+h)-2*tent x+2*tent h-tent (2*h) -
    4*max 0 (tent h-tent x) + max 0 (tent (2*h)-tent (2*x))

private theorem local_period (x h : ℝ) (a b : ℤ) :
    localBalance (x+a) (h+b) = localBalance x h := by
  unfold localBalance
  rw [show (x+a)-(h+b)=(x-h)+((a-b:ℤ):ℝ) by push_cast; ring,
      show (x+a)+(h+b)=(x+h)+((a+b:ℤ):ℝ) by push_cast; ring,
      show 2*(h+b)=2*h+((2*b:ℤ):ℝ) by push_cast; ring,
      show 2*(x+a)=2*x+((2*a:ℤ):ℝ) by push_cast; ring]
  simp only [tent_period]

private theorem local_neg₁ (x h : ℝ) : localBalance (-x) h = localBalance x h := by
  unfold localBalance
  rw [show -x-h=-(x+h) by ring, show -x+h=-(x-h) by ring, mul_neg]
  simp only [tent_neg]; ring

private theorem local_neg₂ (x h : ℝ) : localBalance x (-h) = localBalance x h := by
  simp only [localBalance, sub_neg_eq_add, ←sub_eq_add_neg, mul_neg, tent_neg]; ring

private theorem tent_unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    tent x = min x (1-x) := by
  by_cases h : x ≤ 1/2
  · rw [tent_left h₀ h, min_eq_left (by linarith)]
  · rw [tent_right (by linarith) h₁, min_eq_right (by linarith)]

private theorem local_box {x h : ℝ} (hx : 0≤x) (hx' : x≤1/2)
    (hh : 0≤h) (hh' : h≤1/2) : localBalance x h=0 := by
  have hd : tent (x-h)=|x-h| := by
    by_cases hl : h ≤ x
    · rw [abs_of_nonneg (by linarith), tent_left (by linarith) (by linarith)]
    · rw [←tent_neg, tent_left (by linarith) (by linarith), abs_of_neg (by linarith)]
  unfold localBalance
  rw [hd, tent_unit (x:=x+h) (by linarith) (by linarith),
      tent_unit (x:=2*h) (by linarith) (by linarith),
      tent_unit (x:=2*x) (by linarith) (by linarith),
      tent_left hx hx', tent_left hh hh']
  simp only [min_def, max_def, abs_eq_max_neg]
  split_ifs <;> linarith

private theorem balance (x h : ℝ) : localBalance x h=0 := by
  let a := x-(round x:ℤ)
  let b := h-(round h:ℤ)
  have ha : |a| ≤ 1/2 := abs_sub_round x
  have hb : |b| ≤ 1/2 := abs_sub_round h
  have ht : localBalance a b = localBalance x h := by
    simpa [a,b] using (local_period a b (round x) (round h)).symm
  rw [← ht]
  have hab := local_box (abs_nonneg a) ha (abs_nonneg b) hb
  rcases abs_cases a with ⟨ea,_⟩ | ⟨ea,_⟩ <;>
    rcases abs_cases b with ⟨eb,_⟩ | ⟨eb,_⟩ <;>
    simpa only [ea,eb,local_neg₁,local_neg₂] using hab

noncomputable def excess (x h : ℝ) : ℝ := max 0 (tent h-tent x)

noncomputable def remainder (x h : ℝ) : ℝ :=
  takagi (x-h)+takagi (x+h)-2*takagi x + 2*tent h - 2*excess x h

theorem remainder_step (x h : ℝ) : remainder x h =
    2*excess x h + (1/2)*remainder (2*x) (2*h) := by
  unfold remainder excess
  rw [takagi_step (x-h), takagi_step (x+h), takagi_step x, mul_sub, mul_add]
  have hb := balance x h
  unfold localBalance at hb
  linarith

private theorem takagi_upper (x : ℝ) : takagi x ≤ 2 := by
  calc takagi x ≤ ∑' t : ℕ, (1/2 : ℝ)^t := by
         apply (tent_summable x).tsum_le_tsum _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
         intro t
         apply mul_le_of_le_one_right (by positivity)
         exact (abs_sub_round _).trans (by norm_num)
       _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private theorem remainder_lower (x h : ℝ) : -6 ≤ remainder x h := by
  have ht : 0 ≤ tent x := abs_nonneg _
  have hh : 0 ≤ tent h := abs_nonneg _
  have h' : tent h ≤ 1/2 := abs_sub_round _
  have he : excess x h ≤ 1 := max_le (by norm_num) (by linarith)
  unfold remainder
  linarith [takagi_upper x, takagi_nonneg (x-h), takagi_nonneg (x+h)]

theorem remainder_nonneg (x h : ℝ) : 0 ≤ remainder x h := by
  have hb (t : ℕ) (u v : ℝ) : (1/2:ℝ)^t * (-6) ≤ remainder u v := by
    induction t generalizing u v with
    | zero => simpa using remainder_lower u v
    | succ t ih =>
      rw [remainder_step, pow_succ]
      have := ih (2*u) (2*v)
      have hx : 0 ≤ excess u v := le_max_left .. 
      linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_const (-6)
  exact le_of_tendsto (by simpa using hlim) (Eventually.of_forall (fun t => hb t x h))


/-- Keep the three levels r, r+2, r+3 of the quantitative Boros recurrence.
The omitted nonnegative contributions may be discarded at every depth. -/
theorem three_terms (x h : ℝ) (r : ℕ) :
    16 * excess (2^r*x) (2^r*h) +
    4 * excess (4*(2^r*x)) (4*(2^r*h)) +
    2 * excess (8*(2^r*x)) (8*(2^r*h)) ≤ 8*(2:ℝ)^r*remainder x h := by
  have hskip (t : ℕ) (a b : ℝ) :
      remainder (2^t*a) (2^t*b) ≤ (2:ℝ)^t*remainder a b := by
    induction t generalizing a b with
    | zero => simp
    | succ t ih =>
      have hs := ih (2*a) (2*b)
      have hstep : remainder (2*a) (2*b) ≤ 2*remainder a b := by
        rw [remainder_step a b]
        have : 0 ≤ excess a b := le_max_left ..
        linarith
      rw [pow_succ, mul_assoc, mul_assoc]
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (2:ℝ)^t)])
  let a := (2:ℝ)^r*x
  let b := (2:ℝ)^r*h
  have h₀ := remainder_step a b
  have h₁ := remainder_step (2*a) (2*b)
  have h₂ := remainder_step (4*a) (4*b)
  have h₃ := remainder_step (8*a) (8*b)
  ring_nf at h₀ h₁ h₂ h₃
  have htail := remainder_nonneg (16*a) (16*b)
  have hpos : 0 ≤ excess (2*a) (2*b) := le_max_left ..
  have hfront : remainder a b ≤ (2:ℝ)^r*remainder x h := hskip r x h
  change 16*excess a b + 4*excess (4*a) (4*b) + 2*excess (8*a) (8*b) ≤ _
  ring_nf at htail hpos ⊢
  linarith

/-- The convergent series form of the quantitative Boros identity. -/
theorem remainder_tsum (x h : ℝ) : remainder x h =
    2*∑' t : ℕ, (1/2:ℝ)^t*excess (2^t*x) (2^t*h) := by
  let term (t : ℕ) := (1/2:ℝ)^t*excess (2^t*x) (2^t*h)
  let tail (t : ℕ) := (1/2:ℝ)^t*remainder (2^t*x) (2^t*h)
  have hE (a b : ℝ) : excess a b ≤ 1 := by
    have ha : 0 ≤ tent a := abs_nonneg _
    have hb : tent b ≤ 1/2 := abs_sub_round _
    exact max_le (by norm_num) (by linarith)
  have hs : Summable term := by
    apply Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (le_max_left ..))
      (fun t => mul_le_of_le_one_right (by positivity) (hE _ _))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsum (t : ℕ) : 2*(∑ i ∈ Finset.range t, term i)+tail t = remainder x h := by
    induction t with
    | zero => simp [tail]
    | succ t ih =>
      rw [←ih,Finset.sum_range_succ]
      have hstep := remainder_step (2^t*x) (2^t*h)
      rw [show 2*(2^t*x)=2^(t+1)*x by ring, show 2*(2^t*h)=2^(t+1)*h by ring] at hstep
      dsimp [term,tail]
      rw [hstep,pow_succ]
      ring
  have hupper (a b : ℝ) : remainder a b ≤ 5 := by
    have hB : tent b ≤ 1/2 := abs_sub_round _
    have hX : 0 ≤ excess a b := le_max_left ..
    unfold remainder
    linarith [takagi_nonneg a, takagi_upper (a+b), takagi_upper (a-b)]
  have ht : Tendsto tail atTop (𝓝 0) := by
    apply squeeze_zero (fun t => mul_nonneg (by positivity) (remainder_nonneg ..))
      (fun t => mul_le_mul_of_nonneg_left (hupper _ _) (by positivity))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).mul_const 5
  have hl := (hs.hasSum.tendsto_sum_nat.const_mul 2).add ht
  simp only [hsum,add_zero] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

end
end OddIntervalColoring.Boros