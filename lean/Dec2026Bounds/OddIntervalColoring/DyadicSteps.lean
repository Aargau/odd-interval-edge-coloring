import Dec2026Bounds.OddIntervalColoring.PartATail
import Dec2026Bounds.OddIntervalColoring.PartB
import Dec2026Bounds.OddIntervalColoring.Benchmark
import Dec2026Bounds.OddIntervalColoring.SmallCases
import Dec2026Bounds.OddIntervalColoring.DyadicChain

namespace OddIntervalColoring
namespace EventPathData
noncomputable section

variable {k : ℕ} (E : EventPathData (3*2^k-1) k (V (3*2^k-1)))

private theorem eps_bounds (hk : 2≤k) :
    2^k*E.eps ≤ 19/48 ∧ (Odd k → 6*2^k*E.eps ≤ 9/4) := by
  have hg := eps_bound E hk
  constructor
  · exact hg.trans (family_gap k hk).le
  · rintro ⟨r,hr⟩
    have hh : gap k < 3/8 := by rw [hr]; exact gap_odd r (by omega)
    linarith

private theorem left_le {x : ℕ} (hx : x≤3*2^k-1) : V (3*2^k-1) x ≤ E.Z x := by
  rw [E.left_real]
  exact (E.takagi_lower x hx).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr E.orientation) (by positivity)))

private theorem right_le {x : ℕ} (hx : x≤3*2^k-1) : V (3*2^k-1) x - E.eps*x ≤ E.W x := by
  have hn : 0<3*2^k-1 := by
    have h : 0<(2:ℕ)^k := by positivity
    omega
  rw [E.right_real x hn hx]
  apply sub_le_sub_right
  rw [← V_reflect _ x (by omega) hx]
  exact E.takagi_lower _ (by omega)

private theorem z_lattice (x : ℕ) : ∃ a : ℤ, E.Z x = V (3*2^k) x + a := by
  obtain ⟨z,hz⟩ := V_benchmark_lattice k x
  exact ⟨-E.C x-z, by rw [hz]; unfold Z left; push_cast; ring⟩

private theorem w_lattice (x : ℕ) (hx : x≤3*2^k-1) :
    ∃ a : ℤ, E.W x = V (3*2^k) x + a := by
  let n := 3*2^k-1
  obtain ⟨z,hz⟩ := V_benchmark_lattice k x
  refine ⟨E.C n-E.C (n-x)-((k:ℤ)+2)*x-z, ?_⟩
  rw [hz]
  unfold W right left
  change (((((k:ℤ)+2)*(n-x:ℕ) - 2*E.C (n-x)) -
    (((k:ℤ)+2)*n-2*E.C n):ℤ):ℝ)/2 = _
  have hx' : x≤n := hx
  push_cast [Nat.cast_sub hx']
  ring

private theorem lattice_pair {A B a b : ℝ} (la : ∃ i : ℤ, a=A+i)
    (lb : ∃ i : ℤ, b=B+i) (h : (A<a ∧ B-1<b) ∨ (A-1<a ∧ B<b)) :
    A+B+1 ≤ a+b := by
  obtain ⟨i,rfl⟩ := la
  obtain ⟨j,rfl⟩ := lb
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hi : (0:ℤ) < i := by exact_mod_cast (by linarith : (0:ℝ) < i)
    have hj : (-1:ℤ) < j := by exact_mod_cast (by linarith : (-1:ℝ) < j)
    have hh : (1:ℝ) ≤ i+j := by exact_mod_cast (by omega : (1:ℤ) ≤ i+j)
    linarith
  · have hi : (-1:ℤ) < i := by exact_mod_cast (by linarith : (-1:ℝ) < i)
    have hj : (0:ℤ) < j := by exact_mod_cast (by linarith : (0:ℝ) < j)
    have hh : (1:ℝ) ≤ i+j := by exact_mod_cast (by omega : (1:ℤ) ≤ i+j)
    linarith

include E in
private theorem small_absurd (hk : 2≤k) (hk' : k<7) : False := by
  rcases (by omega : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6) with rfl|rfl|rfl|rfl|rfl
  · exact obstruction_k2 E
  · exact obstruction_k3 E
  · exact obstruction_k4 E
  · exact obstruction_k5 E
  · exact obstruction_k6 E

private theorem neighbours {j s : ℕ} (hk : 7≤k) (hj : j≤k) (hs : s<j)
    (eps : ℝ) (hmax : 6*2^k*eps ≤ 19/8) (hodd : Odd k → 6*2^k*eps ≤ 9/4)
    (hend : j=k → eps≤0) (hexc : Even k → j+1=k → s=0 → eps≤0)
    (hnd : V (3*2^k) (ndY (j-s) s)+eps*ndY (j-s) s-1 < V (3*2^k-1) (ndY (j-s) s)) :
    let v := V (3*2^k)
    let f := fun x => V (3*2^k-1) x-eps*x
    let a := 2^j-2^s
    let b := 2^j+2^s
    (v a < f a ∧ v b-1 < f b) ∨ (v a-1 < f a ∧ v b < f b) := by
  dsimp only
  rcases Nat.even_or_odd (j-s) with ⟨m,hm⟩ | ⟨m,hm⟩
  · have hh : j-s=2*m := by omega
    have hj' : s+2*m=j := by omega
    have h := PartA.comparison_even k s m hk (by omega) (by omega) eps hmax hodd (fun e => hend (by omega))
    dsimp only at h
    rw [hj'] at h
    have hY : ndY (j-s) s=2^j+2^s := by
      rw [ndY, hh, ite_eq_left (by omega), ← hj', pow_add]; ring
    rw [hY] at hnd
    exact Or.inl ⟨by linarith, by linarith⟩
  · have hj' : s+(2*m+1)=j := by omega
    have h := PartA.comparison_odd k s m hk (by omega) eps hmax hodd (fun e => hend (by omega))
      (fun hs0 e => hexc ⟨m+1,by omega⟩ (by omega) hs0)
    dsimp only at h
    rw [hj'] at h
    have hY : ndY (j-s) s=2^j-2^s := by
      rw [ndY,hm,ite_eq_right (by omega),← hj',pow_add 2 s (2*m+1),Nat.mul_sub,Nat.mul_one]
    rw [hY] at hnd
    exact Or.inr ⟨by linarith,by linarith⟩

private theorem capacity_exclusion {k j s : ℕ} (hj : j≤k) (hs : s<j)
    (p : ℕ → ℝ) (eps : ℝ) (hpin : p (2^j) = V (3*2^k) (2^j))
    (hlo : ∀ x ≤ 2^(j+1), V (3*2^k-1) x-eps*x ≤ p x)
    (hlat : ∀ x ≤ 2^(j+1), ∃ z : ℤ, p x = V (3*2^k) x+z)
    (hpair : let v := V (3*2^k)
             let f := fun x => V (3*2^k-1) x-eps*x
             let a := 2^j-2^s
             let b := 2^j+2^s
             (v a < f a ∧ v b-1 < f b) ∨ (v a-1 < f a ∧ v b < f b))
    (cap : (2:ℝ)^s ≤ 2*p (2^j)-p (2^j-2^s)-p (2^j+2^s)) : False := by
  have hpow : (2:ℕ)^s≤2^j := Nat.pow_le_pow_right (by decide) hs.le
  have ha : 2^j-2^s ≤ 2^(j+1) := (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : 2^j+2^s ≤ 2^(j+1) := by rw [pow_succ]; omega
  have la := hlo _ ha
  have lb := hlo _ hb
  have h := lattice_pair (hlat _ ha) (hlat _ hb) (by
    rcases hpair with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl ⟨hl.trans_le la,hr.trans_le lb⟩
    · exact Or.inr ⟨hl.trans_le la,hr.trans_le lb⟩)
  rw [hpin] at cap
  linarith [V_benchmark_second k j s hs hj]

/-- At a pinned forward center every smaller dyadic step violates capacity. -/
theorem dyadic_left_ne {j s : ℕ} (hk : 2≤k) (hj : j≤k) (hs : s<j)
    (hpin : E.left (2^j)=dyadicHeight k j) : E.b (2^j) ≠ 2^s := by
  by_cases hk' : 7≤k
  · have hpow : (2:ℕ)^j≤2^k := Nat.pow_le_pow_right (by decide) hj
    have hN := family_order k hk
    have hm : 2^(j+1)≤familyN k := by rw [pow_succ]; omega
    have pin : E.Z (2^j)=V (3*2^k) (2^j) := by
      rw [Z,hpin]; linarith [bench_height k j hj]
    intro h
    apply capacity_exclusion hj hs E.Z 0 pin
      (fun x hx => by simpa using E.left_le (hx.trans hm))
      (fun x _ => E.z_lattice x)
      (neighbours hk' hj hs 0 (by norm_num) (fun _ => by norm_num) (by simp) (by simp)
        (by simpa using nd_left k j s hk' hj hs))
    have hc := E.left_capacity (2^j) (by positivity) (by change 2^j < familyN k; omega)
    rw [h] at hc
    unfold Z
    push_cast at hc ⊢
    have hreal : (2:ℝ)*2^s ≤ 2*(E.left (2^j):ℝ)-E.left (2^j-2^s)-E.left (2^j+2^s) := by exact_mod_cast hc
    linarith
  · exact (small_absurd E hk (by omega)).elim

/-- The reflected orientation excludes smaller dyadic steps away from the
even-k terminal unit-step exception. -/
theorem dyadic_right_ne {j s : ℕ} (hk : 2≤k) (hj : j<k) (hs : s<j)
    (hex : ¬(Even k ∧ j+1=k ∧ s=0))
    (hpin : E.right (2^j)=dyadicHeight k j) : E.b (familyN k-2^j) ≠ 2^s := by
  by_cases hk' : 7≤k
  · have hpow : (2:ℕ)^j≤2^k := Nat.pow_le_pow_right (by decide) hj.le
    have hN := family_order k hk
    have hm : 2^(j+1)≤familyN k := by rw [pow_succ]; omega
    have pin : E.W (2^j)=V (3*2^k) (2^j) := by
      rw [W,hpin]; linarith [bench_height k j hj.le]
    obtain ⟨he,heodd⟩ := E.eps_bounds hk
    intro h
    apply capacity_exclusion hj.le hs E.W E.eps pin
      (fun x hx => E.right_le (hx.trans hm))
      (fun x hx => E.w_lattice x (hx.trans hm))
      (neighbours hk' hj.le hs E.eps (by linarith) heodd (fun e => by omega)
        (fun a b c => False.elim (hex ⟨a,b,c⟩)) (nd_right k j s E.eps hk' hj hs he))
    have hc := E.right_capacity (2^j) (by positivity) (by change 2^j < familyN k; omega)
    dsimp only at hc
    change E.b (3*2^k-1-2^j)=2^s at h
    rw [h] at hc
    unfold W
    have hreal : (2:ℝ)*2^s ≤ 2*(E.right (2^j):ℝ)-E.right (2^j-2^s)-E.right (2^j+2^s) := by exact_mod_cast hc
    linarith
  · exact (small_absurd E hk (by omega)).elim

#print axioms dyadic_left_ne
#print axioms dyadic_right_ne
end
end EventPathData
end OddIntervalColoring
