import Dec2026Bounds.OddIntervalColoring.SmallCases
import Dec2026Bounds.OddIntervalColoring.PartB
import Dec2026Bounds.OddIntervalColoring.DyadicChain

namespace OddIntervalColoring

theorem gap_adjacent (k : ℕ) (hk : 2 ≤ k) :
    V (familyN k) (2^(k+1)) = (2:ℝ)^k-2*gap k ∧
    V (familyN k) (2^k-1) = (2:ℝ)^k-2*gap k := by
  have h := family_order k hk
  have hs := V_step (n:=familyN k) (x:=2^k) (by omega) (by omega)
  have hpow : (2:ℕ)*2^k=2^(k+1) := by rw [pow_succ]; omega
  rw [hpow] at hs
  push_cast at hs
  have h₁ : V (familyN k) (2^(k+1)) = (2:ℝ)^k-2*gap k := by
    unfold gap
    change _ = (2:ℝ)^k-2*(2^k-V (familyN k) (2^k))
    linarith
  refine ⟨h₁, ?_⟩
  have hh : (familyN k)-2^(k+1)=2^k-1 := by unfold familyN; rw [pow_succ]; omega
  rw [← hh, V_reflect _ _ (by omega) (by omega)]
  exact h₁

theorem nondivisible_left (k j s : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) (hs : s < j) :
    V (3*2^k) (ndY (j-s) s)-1 < V (3*2^k-1) (ndY (j-s) s) := by
  by_cases h : 3 ≤ k
  · exact nd_left_of_three k j s h hj hs
  have he : k=2 := by omega
  subst k
  change V 12 _ -1 < V 11 _
  rw [←value12_exact, ←value11_exact]
  have check : ∀ j : Fin 3, ∀ s : Fin j.val,
      value12 (ndY (j.val-s.val) s.val)-1 < value11 (ndY (j.val-s.val) s.val) := by decide +kernel
  have hc := (Rat.cast_lt (K:=ℝ)).mpr (check ⟨j,by omega⟩ ⟨s,hs⟩)
  push_cast at hc
  exact hc

theorem nondivisible_right (k j s : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hj : j < k) (hs : s < j)
    (he : 2^k*ε ≤ 19/48) :
    V (3*2^k) (ndY (j-s) s)+ε*ndY (j-s) s-1 < V (3*2^k-1) (ndY (j-s) s) := by
  by_cases h : 3 ≤ k
  · exact nd_right_of_three k j s ε h hj hs he
  have h₁ : k=2 := by omega
  have h₂ : j=1 := by omega
  have h₃ : s=0 := by omega
  subst k j s
  change V 12 1+ε*1-1 < V 11 1
  rw [←value12_exact, ←value11_exact]
  have hc₁ : value12 1 = 2 := by decide +kernel
  have hc₂ : value11 1 = 59/31 := by decide +kernel
  rw [hc₁,hc₂]
  norm_num at he ⊢
  linarith

/-- Signed version of Lin's scaled Takagi potential for the lattice congruence. -/
noncomputable def VInt (n : ℕ) (x : ℤ) : ℝ := (n:ℝ)/2*takagi ((x:ℝ)/n)

theorem VInt_benchmark_lattice (k : ℕ) (x : ℤ) :
    ∃ z : ℤ, VInt (3*2^k) x = ((k:ℝ)+2)*x/2 + z := by
  cases x with
  | ofNat m => exact V_benchmark_lattice k m
  | negSucc m =>
    obtain ⟨z,hz⟩ := V_benchmark_lattice k (m+1)
    refine ⟨z+((k:ℤ)+2)*(m+1), ?_⟩
    unfold VInt V at *
    push_cast at *
    rw [neg_div, takagi_neg]
    linarith

end OddIntervalColoring

