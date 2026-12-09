import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Image

namespace OddIntervalColoring

/-- The colors on the edges incident to vertex `u`. -/
def spectrum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (color : Fin n → Fin n → ℕ) (u : Fin n) : Finset ℕ :=
  (Finset.univ.filter (G.Adj u)).image (color u)

/-- Symmetric edge labels are a proper coloring, use exactly colors 1 through w,
and have a contiguous, nonempty spectrum at each nonisolated vertex. -/
structure IsIntervalColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (color : Fin n → Fin n → ℕ) (w : ℕ) : Prop where
  symmetric : ∀ u v, color u v = color v u
  inRange : ∀ u v, G.Adj u v → color u v ∈ Finset.Icc 1 w
  proper : ∀ u v z, G.Adj u v → G.Adj u z → color u v = color u z → v = z
  uses : ∀ c ∈ Finset.Icc 1 w, ∃ u v, G.Adj u v ∧ color u v = c
  contiguous : ∀ u, (∃ v, G.Adj u v) → ∃ a b, a ≤ b ∧ spectrum G color u = Finset.Icc a b

def ExistsValidIntervalColoring (n w : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj) (color : Fin n → Fin n → ℕ),
    @IsIntervalColoring n G d color w

/-- The matrix records undirected edge labels; zero denotes absence. The remaining
tables supply inverse lookups for kernel-efficient verification. -/
structure Witness where
  matrix : Array (Array ℕ)
  inverse : Array (Array ℕ)
  low : Array ℕ
  high : Array ℕ
  owner : Array ℕ

private def entry (a : Array (Array ℕ)) (u v : ℕ) : ℕ := (a[u]?.getD #[])[v]?.getD 0
private def atIdx (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

private def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => below f i && f i

private theorem below_true {f : ℕ → Bool} {n : ℕ} (h : below f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hp, hn⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih hp hlt
    · exact hn

def checkWitness (n w : ℕ) (t : Witness) : Bool :=
  (below (fun u =>
    let lo := atIdx t.low u
    let hi := atIdx t.high u
    (decide (1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ w ∧ entry t.matrix u u = 0)) &&
    (below (fun v =>
      let c := entry t.matrix u v
      decide (c = entry t.matrix v u ∧
        (c ≠ 0 → lo ≤ c ∧ c ≤ hi ∧ entry t.inverse u c = v))) n) &&
    (below (fun j =>
      let c := lo + j
      let v := entry t.inverse u c
      decide (v < n ∧ entry t.matrix u v = c)) (hi + 1 - lo))) n) &&
  (below (fun j =>
    let c := j + 1
    let u := atIdx t.owner c
    decide (u < n ∧ atIdx t.low u ≤ c ∧ c ≤ atIdx t.high u)) w)

theorem checkWitness_sound {n w : ℕ} {t : Witness} (h : checkWitness n w t = true) :
    ExistsValidIntervalColoring n w := by
  obtain ⟨hrows, hused⟩ := Bool.and_eq_true_iff.mp h
  have row (u : Fin n) := below_true hrows u.isLt
  have bounds (u : Fin n) : 1 ≤ atIdx t.low u ∧ atIdx t.low u ≤ atIdx t.high u ∧
      atIdx t.high u ≤ w ∧ entry t.matrix u u = 0 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (row u)).1).1
  have pair (u v : Fin n) : entry t.matrix u v = entry t.matrix v u ∧
      (entry t.matrix u v ≠ 0 → atIdx t.low u ≤ entry t.matrix u v ∧
       entry t.matrix u v ≤ atIdx t.high u ∧ entry t.inverse u (entry t.matrix u v) = v) :=
    of_decide_eq_true (below_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (row u)).1).2 v.isLt)
  have cover (u : Fin n) (c : ℕ) (hc : atIdx t.low u ≤ c ∧ c ≤ atIdx t.high u) :
      ∃ v : Fin n, entry t.matrix u v = c := by
    have hj : c - atIdx t.low u < atIdx t.high u + 1 - atIdx t.low u := by omega
    have hlookup : entry t.inverse u (atIdx t.low u + (c - atIdx t.low u)) < n ∧
        entry t.matrix u (entry t.inverse u (atIdx t.low u + (c - atIdx t.low u))) =
          atIdx t.low u + (c - atIdx t.low u) :=
      of_decide_eq_true (below_true (Bool.and_eq_true_iff.mp (row u)).2 hj)
    rw [Nat.add_sub_of_le hc.1] at hlookup
    exact ⟨⟨_, hlookup.1⟩, hlookup.2⟩
  let color (u v : Fin n) := entry t.matrix u v
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => color u v ≠ 0
      symm := ⟨fun u v h => fun hz => h ((pair u v).1.trans hz)⟩
      loopless := ⟨fun u h => h (bounds u).2.2.2⟩ }
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (color u v ≠ 0))
  refine ⟨G, inferInstance, color, ?_⟩
  constructor
  · exact fun u v => (pair u v).1
  · intro u v hv
    obtain ⟨hl, hh, _⟩ := (pair u v).2 hv
    exact Finset.mem_Icc.mpr ⟨(bounds u).1.trans hl, hh.trans (bounds u).2.2.1⟩
  · intro u v z hv hz he
    change entry t.matrix u v = entry t.matrix u z at he
    apply Fin.ext
    rw [← ((pair u v).2 hv).2.2, ← ((pair u z).2 hz).2.2, he]
  · intro c hc
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hc
    have hj : c - 1 < w := by omega
    have ho : atIdx t.owner (c - 1 + 1) < n ∧
        atIdx t.low (atIdx t.owner (c - 1 + 1)) ≤ c - 1 + 1 ∧
        c - 1 + 1 ≤ atIdx t.high (atIdx t.owner (c - 1 + 1)) :=
      of_decide_eq_true (below_true hused hj)
    rw [Nat.sub_add_cancel hl] at ho
    let u : Fin n := ⟨_, ho.1⟩
    obtain ⟨v, hv⟩ := cover u c ho.2
    exact ⟨u, v, fun hzero => by change entry t.matrix u v = 0 at hzero; omega, hv⟩
  · intro u _
    refine ⟨_, _, (bounds u).2.1, ?_⟩
    ext c
    constructor
    · intro hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_Icc.mpr ⟨((pair u v).2 (Finset.mem_filter.mp hv).2).1,
        ((pair u v).2 (Finset.mem_filter.mp hv).2).2.1⟩
    · intro hc
      have hmem := Finset.mem_Icc.mp hc
      obtain ⟨v, hv⟩ := cover u c hmem
      apply Finset.mem_image.mpr
      have hpos := (bounds u).1.trans hmem.1
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz => by
        change entry t.matrix u v = 0 at hz
        omega⟩, hv⟩

end OddIntervalColoring
