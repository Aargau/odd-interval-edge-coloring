import Dec2026Bounds.OddIntervalColoring.FiniteInterface

namespace OddIntervalColoring

/-- Integer constraints consumed by the finite certificates. Each field follows
from an event-path condition at the same vertex or window. -/
structure ReplayFacts (n : ℕ) (C : ℕ → ℤ) (b : ℕ → ℕ) : Prop where
  b_zero : b 0 = 0
  b_end : b n = 0
  range : ∀ x, 0 < x → x < n → 1 ≤ b x ∧ b x ≤ x ∧ b x ≤ n-x
  lipschitz : ∀ x, x < n → b (x+1) ≤ b x+1 ∧ b x ≤ b (x+1)+1
  curv : ∀ x, 0 < x → x < n → C (x-1)+C (x+1)-2*C x ≤ 2
  cap : ∀ x, 0 < x → x < n → (b x:ℤ) ≤ C (x-b x)+C (x+b x)-2*C x
  window : ∀ x y, 0 < x → x ≤ y → y < n → y-x < b x+b y →
    (2:ℤ)*(y-x+1:ℕ)-(min (n-1) (y-x+b x+b y-1):ℕ) ≤ C (y+1)-C y-C x+C (x-1)

theorem EventPathData.replayFacts {n k : ℕ} {P : ℕ → ℝ} (E : EventPathData n k P) :
    ReplayFacts n E.C E.b :=
  ⟨E.b_zero,E.b_end,E.b_range,E.b_lipschitz,E.curvature_upper,E.capacity,E.windowC⟩

namespace ReplayFacts

variable {n x y v : ℕ} {C : ℕ → ℤ} {b : ℕ → ℕ} (R : ReplayFacts n C b)
include R

theorem curvLo {a c z : ℤ} (ha : a ≤ C (x-1)) (hc : c ≤ C (x+1))
    (hx : 0<x := by decide) (hn : x<n := by decide)
    (hz : 2*z ≤ a+c-1 := by decide) : z ≤ C x := by
  have h := R.curv x hx hn
  omega

theorem curvHiLeft {a c z : ℤ} (ha : C x ≤ a) (hc : c ≤ C (x+1))
    (hx : 0<x := by decide) (hn : x<n := by decide)
    (hz : 2*a-c+2 ≤ z := by decide) : C (x-1) ≤ z := by
  have h := R.curv x hx hn
  omega

theorem curvHiRight {a c z : ℤ} (ha : C x ≤ a) (hc : c ≤ C (x-1))
    (hx : 0<x := by decide) (hn : x<n := by decide)
    (hz : 2*a-c+2 ≤ z := by decide) : C (x+1) ≤ z := by
  have h := R.curv x hx hn
  omega

theorem capNe {a c d : ℤ} (ha : C (x-v) ≤ a) (hc : C (x+v) ≤ c) (hd : d ≤ C x)
    (hx : 0<x := by decide) (hn : x<n := by decide)
    (hz : a+c-2*d < (v:ℤ) := by decide) : b x ≠ v := by
  intro he
  have h := R.cap x hx hn
  rw [he] at h
  omega

theorem capHi {a c z : ℤ} (he : b x = v) (ha : C (x-v) ≤ a) (hc : C (x+v) ≤ c)
    (hx : 0<x := by decide) (hn : x<n := by decide)
    (hz : a+c-(v:ℤ) < 2*(z+1) := by decide) : C x ≤ z := by
  have h := R.cap x hx hn
  rw [he] at h
  omega

theorem capLoLeft {a c z : ℤ} (he : b x = v) (ha : a ≤ C x) (hc : C (x+v) ≤ c)
    (hx : 0<x := by decide) (hn : x<n := by decide)
    (hz : z ≤ 2*a+(v:ℤ)-c := by decide) : z ≤ C (x-v) := by
  have h := R.cap x hx hn
  rw [he] at h
  omega

theorem capLoRight {a c z : ℤ} (he : b x = v) (ha : a ≤ C x) (hc : C (x-v) ≤ c)
    (hx : 0<x := by decide) (hn : x<n := by decide)
    (hz : z ≤ 2*a+(v:ℤ)-c := by decide) : z ≤ C (x+v) := by
  have h := R.cap x hx hn
  rw [he] at h
  omega

theorem lipLoForward {a z : ℕ} (ha : a ≤ b x) (hn : x<n := by decide)
    (hz : z ≤ a-1 := by decide) : z ≤ b (x+1) := by
  have h := (R.lipschitz x hn).2
  omega

theorem lipHiForward {a z : ℕ} (ha : b x ≤ a) (hn : x<n := by decide)
    (hz : a+1 ≤ z := by decide) : b (x+1) ≤ z := by
  have h := (R.lipschitz x hn).1
  omega

theorem lipLoBack {a z : ℕ} (ha : a ≤ b (x+1)) (hn : x<n := by decide)
    (hz : z ≤ a-1 := by decide) : z ≤ b x := by
  have h := (R.lipschitz x hn).1
  omega

theorem lipHiBack {a z : ℕ} (ha : b (x+1) ≤ a) (hn : x<n := by decide)
    (hz : a+1 ≤ z := by decide) : b x ≤ z := by
  have h := (R.lipschitz x hn).2
  omega

/-- Required deficit over an inclusive window, using upper bounds on its
two endpoint step sizes. -/
def required (n x y bx by' : ℕ) : ℤ :=
  (2:ℤ)*(y-x+1:ℕ)-(min (n-1) (y-x+bx+by'-1):ℕ)

private theorem limitedWindow {a A d D : ℕ} (h₁ : a ≤ b x) (h₂ : b x ≤ A)
    (h₃ : d ≤ b y) (h₄ : b y ≤ D) (hx : 0<x) (hxy : x≤y) (hn : y<n) (ho : y-x<a+d) :
    required n x y A D ≤ C (y+1)-C y-C x+C (x-1) := by
  have h := R.window x y hx hxy hn (by omega)
  have hh : min (n-1) (y-x+b x+b y-1) ≤ min (n-1) (y-x+A+D-1) :=
    min_le_min_left _ (by omega)
  unfold required
  omega

theorem winLoNext {a A d D : ℕ} {j u p z : ℤ}
    (h₁ : a ≤ b x) (h₂ : b x ≤ A) (h₃ : d ≤ b y) (h₄ : b y ≤ D)
    (hj : j ≤ C y) (hu : u ≤ C x) (hp : C (x-1) ≤ p)
    (hx : 0<x := by decide) (hxy : x≤y := by decide) (hn : y<n := by decide)
    (ho : y-x<a+d := by decide) (hz : z ≤ required n x y A D+j+u-p := by decide) : z ≤ C (y+1) := by
  have h := R.limitedWindow h₁ h₂ h₃ h₄ hx hxy hn ho
  omega

theorem winHiY {a A d D : ℕ} {i u p z : ℤ}
    (h₁ : a ≤ b x) (h₂ : b x ≤ A) (h₃ : d ≤ b y) (h₄ : b y ≤ D)
    (hi : C (y+1) ≤ i) (hu : u ≤ C x) (hp : C (x-1) ≤ p)
    (hx : 0<x := by decide) (hxy : x≤y := by decide) (hn : y<n := by decide)
    (ho : y-x<a+d := by decide) (hz : i-required n x y A D-u+p ≤ z := by decide) : C y ≤ z := by
  have h := R.limitedWindow h₁ h₂ h₃ h₄ hx hxy hn ho
  omega

theorem winHiX {a A d D : ℕ} {i j p z : ℤ}
    (h₁ : a ≤ b x) (h₂ : b x ≤ A) (h₃ : d ≤ b y) (h₄ : b y ≤ D)
    (hi : C (y+1) ≤ i) (hj : j ≤ C y) (hp : C (x-1) ≤ p)
    (hx : 0<x := by decide) (hxy : x≤y := by decide) (hn : y<n := by decide)
    (ho : y-x<a+d := by decide) (hz : i-j-required n x y A D+p ≤ z := by decide) : C x ≤ z := by
  have h := R.limitedWindow h₁ h₂ h₃ h₄ hx hxy hn ho
  omega

theorem winLoPrev {a A d D : ℕ} {i j u z : ℤ}
    (h₁ : a ≤ b x) (h₂ : b x ≤ A) (h₃ : d ≤ b y) (h₄ : b y ≤ D)
    (hi : C (y+1) ≤ i) (hj : j ≤ C y) (hu : u ≤ C x)
    (hx : 0<x := by decide) (hxy : x≤y := by decide) (hn : y<n := by decide)
    (ho : y-x<a+d := by decide) (hz : z ≤ required n x y A D+u-i+j := by decide) : z ≤ C (x-1) := by
  have h := R.limitedWindow h₁ h₂ h₃ h₄ hx hxy hn ho
  omega

theorem winFalse {a A d D : ℕ} {i j u p : ℤ}
    (h₁ : a ≤ b x) (h₂ : b x ≤ A) (h₃ : d ≤ b y) (h₄ : b y ≤ D)
    (hi : C (y+1) ≤ i) (hj : j ≤ C y) (hu : u ≤ C x) (hp : C (x-1) ≤ p)
    (hx : 0<x := by decide) (hxy : x≤y := by decide) (hn : y<n := by decide)
    (ho : y-x<a+d := by decide) (hz : i-j-u+p < required n x y A D := by decide) : False := by
  have h := R.limitedWindow h₁ h₂ h₃ h₄ hx hxy hn ho
  omega

theorem winNeX {d D : ℕ} {i j u p : ℤ} (h₃ : d ≤ b y) (h₄ : b y ≤ D)
    (hi : C (y+1) ≤ i) (hj : j ≤ C y) (hu : u ≤ C x) (hp : C (x-1) ≤ p)
    (hx : 0<x := by decide) (hxy : x≤y := by decide) (hn : y<n := by decide)
    (ho : y-x<v+d := by decide) (hz : i-j-u+p < required n x y v D := by decide) : b x ≠ v := by
  intro he
  exact R.winFalse he.ge he.le h₃ h₄ hi hj hu hp hx hxy hn ho hz

theorem winNeY {a A : ℕ} {i j u p : ℤ} (h₁ : a ≤ b x) (h₂ : b x ≤ A)
    (hi : C (y+1) ≤ i) (hj : j ≤ C y) (hu : u ≤ C x) (hp : C (x-1) ≤ p)
    (hx : 0<x := by decide) (hxy : x≤y := by decide) (hn : y<n := by decide)
    (ho : y-x<a+v := by decide) (hz : i-j-u+p < required n x y A v := by decide) : b y ≠ v := by
  intro he
  exact R.winFalse h₁ h₂ he.ge he.le hi hj hu hp hx hxy hn ho hz

end ReplayFacts
end OddIntervalColoring
