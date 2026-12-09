import Dec2026Bounds.OddIntervalColoring.DyadicSteps
import Dec2026Bounds.OddIntervalColoring.Endpoints
import Dec2026Bounds.OddIntervalColoring.NonPowerSteps
import Dec2026Bounds.OddIntervalColoring.WindowBounds

namespace OddIntervalColoring

private theorem half_size (k : ℕ) (hk : 2≤k) : 2^k = 2*2^(k-1) := by
  rw [← pow_succ',Nat.sub_add_cancel (by omega)]

private theorem height_full (k : ℕ) : dyadicHeight k k = 2*((2^k:ℕ):ℤ) := by
  unfold dyadicHeight; push_cast; ring

private theorem height_half (k : ℕ) (hk : 2≤k) :
    dyadicHeight k (k-1) = 3*((2^(k-1):ℕ):ℤ) := by
  unfold dyadicHeight
  push_cast [Nat.cast_sub (show 1≤k by omega)]
  ring

private theorem forward_three {k j b : ℕ} (E : FamilyPath k) (hends : EndBounds E)
    (hk : 2≤k) (hj : j≤k) (hthree : 2^(k-j)*b=3)
    (hpin : E.left (2^j)=dyadicHeight k j) : E.b (2^j) ≠ b := by
  have he : j=k := by
    by_contra h
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show k-j≠0 by omega)
    rw [hd,pow_succ,show 2^d*2*b=2*(2^d*b) by ring] at hthree
    omega
  subst j
  simp only [Nat.sub_self,pow_zero,one_mul] at hthree
  subst b
  intro h
  have hn := family_order k hk
  have hc := E.left_capacity (2^k) (by positivity) (by omega)
  rw [h,hpin,height_full] at hc
  have hh := hends.three
  norm_num only [Nat.cast_ofNat] at hc
  omega

/-- At the reflected terminal center a unit step would force a neighbor
whose only possible steps, one and two, both violate capacity. -/
private theorem backward_terminal {k : ℕ} (E : FamilyPath k) (hends : EndBounds E)
    (hk : 2≤k) (hev : Even k)
    (hpin : E.right (2^(k-1))=dyadicHeight k (k-1)) :
    E.b (familyN k-2^(k-1)) ≠ 1 := by
  let r := 2^(k-1)
  have hr : 0<r := Nat.two_pow_pos _
  have hs := half_size k hk
  change 2^k=2*r at hs
  have hn := family_order k hk
  have hp : E.right r=3*(r:ℤ) := hpin.trans (height_half k hk)
  obtain ⟨hm1, hp1, hp2, hp3⟩ := hends.exception hev
  change 3*(r:ℤ)-2 ≤ E.right (r-1) at hm1
  change 3*(r:ℤ) ≤ E.right (r+1) at hp1
  change 3*(r:ℤ)+2 ≤ E.right (r+2) at hp2
  change 3*(r:ℤ) ≤ E.right (r+3) at hp3
  intro hstep
  change E.b (familyN k-r)=1 at hstep
  have hc := E.right_capacity r hr (by omega)
  dsimp only at hc
  rw [hstep,hp] at hc
  have he : E.right (r+1)=3*(r:ℤ) := by omega
  have hnext := E.backward.next_b r (by omega)
  change E.b (familyN k-(r+1)) ≤ E.b (familyN k-r)+1 at hnext
  have hrange := (E.backward.range_b (r+1) (by omega) (by omega)).1
  change 1 ≤ E.b (familyN k-(r+1)) at hrange
  have c := E.right_capacity (r+1) (by omega) (by omega)
  dsimp only at c
  rcases (by omega : E.b (familyN k-(r+1))=1 ∨ E.b (familyN k-(r+1))=2) with h|h
  · rw [h,he,show r+1-1=r by omega, hp, show r+1+1=r+2 by omega] at c
    omega
  · rw [h,he,show r+1-2=r-1 by omega,show r+1+2=r+3 by omega] at c
    omega

private theorem left_chain_from_bounds {k : ℕ} (E : FamilyPath k) (hk : 2≤k)
    (hends : EndBounds E) : ∀ j ≤ k, E.left (2^j)=dyadicHeight k j ∧ E.b (2^j)=2^j := by
  have hn := family_order k hk
  apply E.forward.forced_chain k k (by omega)
  · simp [EventPathData.forward, EventPathData.left,E.C_one, dyadicHeight]
  · exact left_center_lower E hk
  · intro j hj pin b hb hs
    change E.left (2^j)=_ at pin
    change E.b (2^j)≠b
    by_cases hp : ∃ s : ℕ, b=2^s
    · obtain ⟨s,rfl⟩ := hp
      have hsj : s<j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hs
      exact E.dyadic_left_ne hk hj hsj pin
    · have hnp : ∀ s : ℕ, b≠2^s := fun s h => hp ⟨s,h⟩
      by_cases h3 : 2^(k-j)*b=3
      · exact forward_three E hends hk hj h3 pin
      · exact left_nonpower_excluded E hk hj hb hs hnp h3 pin

private theorem right_chain_from_bounds {k : ℕ} (E : FamilyPath k) (hk : 2≤k)
    (hends : EndBounds E) :
    ∀ j ≤ k-1, E.right (2^j)=dyadicHeight k j ∧ E.b (familyN k-2^j)=2^j := by
  have hn := family_order k hk
  have hs := half_size k hk
  apply E.backward.forced_chain k (k-1) (by omega)
  · change E.right 1 = _
    unfold EventPathData.right EventPathData.left dyadicHeight
    have hp : 1≤familyN k := by omega
    push_cast [Nat.cast_sub hp]
    simp only [one_mul,sub_zero]
    linarith [E.total_deficit]
  · intro j hj
    exact right_center_lower E hk j (by omega)
  · intro j hj pin b hb hsmall
    change E.right (2^j)=_ at pin
    change E.b (familyN k-2^j)≠b
    by_cases hp : ∃ s : ℕ, b=2^s
    · obtain ⟨s,rfl⟩ := hp
      have hsj : s<j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hsmall
      by_cases ex : Even k ∧ j+1=k ∧ s=0
      · rcases ex with ⟨hev,hj',rfl⟩
        have he : j=k-1 := by omega
        subst j
        simpa using backward_terminal E hends hk hev pin
      · exact E.dyadic_right_ne hk (by omega) hsj ex pin
    · exact right_nonpower_excluded E hk (by omega) hb hsmall (fun s h => hp ⟨s,h⟩) pin

private theorem finite_absurd {k : ℕ} (E : FamilyPath k) (hk : 2≤k) (hk' : k<7) : False := by
  rcases (by omega : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6) with rfl|rfl|rfl|rfl|rfl
  · exact obstruction_k2 E
  · exact obstruction_k3 E
  · exact obstruction_k4 E
  · exact obstruction_k5 E
  · exact obstruction_k6 E

private theorem final_window {k : ℕ} (E : FamilyPath k) (hk : 2≤k) (H : EndBounds E) : False := by
  let r := 2^(k-1)
  have hs : 2^k=2*r := half_size k hk
  have hn : familyN k=6*r-1 := by unfold familyN; rw [hs]; omega
  obtain ⟨hleft,bx⟩ := left_chain_from_bounds E hk H k (by omega)
  obtain ⟨hright,by'⟩ := right_chain_from_bounds E hk H (k-1) (by omega)
  rw [height_full] at hleft
  rw [height_half k hk] at hright
  change E.right r=3*(r:ℤ) at hright
  change E.b (familyN k-r)=r at by'
  have hw := E.window_slope r (Nat.two_pow_pos _) hn (hs ▸ bx) by'
  rw [← hs,hleft,hright] at hw
  have ends := H.slopes
  change _+3*(r:ℤ)-2 ≤ _ + E.right (r-1) at ends
  omega

/-- Lemma 2.5, forward doubling chain, in doubled integer units. -/
theorem lemma25_left (k : ℕ) (hk : 2≤k) (E : FamilyPath k) :
    ∀ j ≤ k, E.left (2^j)=dyadicHeight k j ∧ E.b (2^j)=2^j := by
  by_cases h : 7≤k
  · exact left_chain_from_bounds E hk (endBounds k h E)
  · exact (finite_absurd E hk (by omega)).elim

/-- Lemma 2.5, reflected doubling chain. -/
theorem lemma25_right (k : ℕ) (hk : 2≤k) (E : FamilyPath k) :
    ∀ j ≤ k-1, E.right (2^j)=dyadicHeight k j ∧ E.b (familyN k-2^j)=2^j := by
  by_cases h : 7≤k
  · exact right_chain_from_bounds E hk (endBounds k h E)
  · exact (finite_absurd E hk (by omega)).elim

/-- The last forward capacity inequality also pins the site beyond the chain. -/
theorem lemma25_left_next (k : ℕ) (hk : 2≤k) (E : FamilyPath k) :
    E.Z (2^(k+1)) = (2:ℝ)^k := by
  let B : ℕ := 2^k
  have hsize := family_order k hk
  have he : 2^(k+1) = B+B := by dsimp [B]; rw [pow_succ]; omega
  change 2*B+2 ≤ familyN k at hsize
  obtain ⟨hx,hb⟩ := lemma25_left k hk E k le_rfl
  rw [height_full] at hx
  change E.left B=2*(B:ℤ) at hx
  change E.b B=B at hb
  have hc := E.left_capacity B (Nat.two_pow_pos _) (by omega)
  rw [hb, Nat.sub_self, show E.left 0=0 by simp [EventPathData.left,E.C_zero], hx, ← he] at hc
  have hl := E.takagi_lower (2^(k+1)) (by rw [he]; omega)
  change V (familyN k) _ ≤ E.U _ at hl
  rw [(gap_adjacent k hk).1] at hl
  have hZ := E.left_real (2^(k+1))
  have hg := family_gap k hk
  have hpos : 0 ≤ E.eps*(2^(k+1):ℕ) := mul_nonneg (sub_nonneg.mpr E.orientation) (by positivity)
  have hlow : (B:ℝ)-1 < E.Z (2^(k+1)) := by
    dsimp only [B]; push_cast
    linarith
  let z : ℤ := ((k:ℤ)+2)*B-E.C (2^(k+1))
  have hz : E.Z (2^(k+1))=(z:ℝ) := by
    unfold EventPathData.Z EventPathData.left
    change _ = (((((k:ℤ)+2)*B)-E.C (2^(k+1)) : ℤ):ℝ)
    rw [he]; push_cast; ring
  rw [hz] at hlow ⊢
  have hlint : (B:ℤ)-1 < z := by exact_mod_cast hlow
  have hreal : 2*(B:ℝ) ≤ 2*(2*(B:ℝ))-0-E.left (2^(k+1)) := by exact_mod_cast hc
  change (E.left (2^(k+1)):ℝ)/2=(z:ℝ) at hz
  have hupper : z ≤ (B:ℤ) := by exact_mod_cast (by linarith : (z:ℝ) ≤ (B:ℝ))
  have hh : z=(B:ℤ) := by omega
  exact_mod_cast hh

/-- No event path satisfies Lin's conditions at the candidate maximum span
for n = 3·2^k−1, for every k ≥ 2. -/
theorem theorem1_obstruction (k : ℕ) (hk : 2≤k) (E : FamilyPath k) : False := by
  by_cases h : 7≤k
  · exact final_window E hk (endBounds k h E)
  · exact finite_absurd E hk (by omega)

#print axioms lemma25_left
#print axioms lemma25_right
#print axioms lemma25_left_next
#print axioms theorem1_obstruction
end OddIntervalColoring
