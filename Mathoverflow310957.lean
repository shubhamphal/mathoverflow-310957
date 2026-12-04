module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

/-!
# The Planar Hölder Isoperimetric Problem: Non-Optimality of Circles and Fractal Regularity

Complete resolution of MathOverflow Question 310957 (posed by `mdr`, September 19, 2018) for every
radius `r > 0` and every Hölder exponent `α ∈ (1/2, 1)`.
-/

namespace Mathoverflow310957

/-- Two-dimensional Euclidean vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i.val = 0 then x else y)

/-- The circle `S_r` of radius `r` centered at the origin in `ℝ²`. -/
def circleOfRadius (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = r}

/-- The geodesic path metric `d(x, y) = r * θ` on `S_r`, where `θ ∈ [0, π]` is the angle between
the vectors `x` and `y`. -/
noncomputable def circlePathDist (r : ℝ) (x y : circleOfRadius r) : ℝ :=
  r * InnerProductGeometry.angle x.1 y.1

/-- Admissibility condition `‖f x - f y‖ ≤ d(x, y) ^ α` for all `x, y ∈ S_r` (with no further
assumptions on `f`). -/
def IsHolderCurve (r α : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x y : circleOfRadius r, ‖f x - f y‖ ≤ circlePathDist r x y ^ α

/-- Continuous counterclockwise angular lift `φ : [0, 2π] → ℝ` of `t ↦ f(r cos t, r sin t) - z`. -/
def IsAngularLift (r : ℝ) (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc 0 (2 * Real.pi)) ∧
    ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ x : circleOfRadius r,
      x.1 = planeVec (r * Real.cos t) (r * Real.sin t) →
      f x - z = ‖f x - z‖ • planeVec (Real.cos (φ t)) (Real.sin (φ t))

/-- Predicate asserting that `f` has topological winding number `k ∈ ℤ` around `z ∈ ℝ² \ f(S_r)`. -/
def HasWindingNumber (r : ℝ) (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (k : ℤ) : Prop :=
  z ∉ Set.range f ∧
    ∃ φ : ℝ → ℝ, IsAngularLift r f z φ ∧
      φ (2 * Real.pi) - φ 0 = 2 * Real.pi * (k : ℝ)

/-- The topological winding number of `f` around `z ∈ ℝ²`, equal to `0` on `f(S_r)`. -/
noncomputable def windingNumber (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  @dite ℤ (∃ k : ℤ, HasWindingNumber r f z k) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

/-- The signed enclosed area of `f(S_r)`, defined as the Lebesgue integral over `ℝ²` of the winding
number relative to `f(S_r)`. -/
noncomputable def enclosedArea (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 2), (windingNumber r f z : ℝ)

/-- The unsigned enclosed area of `f(S_r)`, defined as the Lebesgue integral over `ℝ²` of the
absolute winding number `|windingNumber r f z|`. -/
noncomputable def unsignedEnclosedArea (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 2), |(windingNumber r f z : ℝ)|

/-- Predicate asserting that the image `f(S_r)` equals a Euclidean circle of positive radius. -/
def MapsOntoCircle (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
    0 < R ∧ Set.range f = {p : EuclideanSpace ℝ (Fin 2) | ‖p - c‖ = R}

/-- Predicate asserting that the image `f(S_r)` is contained in some Euclidean circle (allowing
degenerate radius `R = 0` or proper circular arcs). -/
def MapsIntoCircle (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
    0 ≤ R ∧ Set.range f ⊆ {p : EuclideanSpace ℝ (Fin 2) | ‖p - c‖ = R}

/-- Predicate asserting that `f` is a positively oriented constant-speed (degree-`1`)
parametrization of a circle of radius `R` centered at `c`. -/
def IsUniformCircleParam (r : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ φ₀ : ℝ, ∀ (t : ℝ) (x : circleOfRadius r),
    x.1 = planeVec (r * Real.cos t) (r * Real.sin t) →
    f x = c + R • planeVec (Real.cos (t + φ₀)) (Real.sin (t + φ₀))

/-- Predicate asserting that `f` is a continuous polar star-shaped curve
`f(r cos t, r sin t) = c + ρ(t) (cos(t + φ₀), sin(t + φ₀))` with `ρ ≥ 0` and `2π`-periodic. -/
def IsPolarStarShaped (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (φ₀ : ℝ) (ρ : ℝ → ℝ),
    Continuous ρ ∧ Function.Periodic ρ (2 * Real.pi) ∧ (∀ t : ℝ, 0 ≤ ρ t) ∧
      ∀ (t : ℝ) (x : circleOfRadius r),
        x.1 = planeVec (r * Real.cos t) (r * Real.sin t) →
        f x = c + ρ t • planeVec (Real.cos (t + φ₀)) (Real.sin (t + φ₀))

/-- The `k`-th complex Fourier coefficient `(2π)⁻¹ ∫₀²π F(t) e^{-i k t} dt` of `f` under the
canonical identification `ℝ² ≃ ℂ` and counterclockwise angular parametrization of `S_r`. -/
noncomputable def loopFourierCoeff (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (k : ℤ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      @dite ℂ (∃ x : circleOfRadius r, x.1 = planeVec (r * Real.cos t) (r * Real.sin t))
        (Classical.propDecidable _)
        (fun h =>
          (⟨(f (Classical.choose h)).ofLp 0, (f (Classical.choose h)).ofLp 1⟩ : ℂ) *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
        (fun _ => 0)

/-- The optimal unit-scale circle radius `R_*(α) = inf_{θ ∈ (0, π]} θ^α / (2 sin(θ/2))`. -/
noncomputable def optimalCircleRadius (α : ℝ) : ℝ :=
  sInf {q : ℝ | ∃ θ ∈ Set.Ioc 0 Real.pi, q = θ ^ α / (2 * Real.sin (θ / 2))}

/-- The normalized sinc-squared constant `I₀ = ∫₀^{π/2} (sin u / u)² du`. -/
noncomputable def sincSqConst : ℝ :=
  ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u / u) ^ 2

/-- The supremum `A_max(r, α)` of `enclosedArea r f` over all `α`-Hölder maps `f : S_r → ℝ²`. -/
noncomputable def maxEnclosedArea (r α : ℝ) : ℝ :=
  sSup {A : ℝ | ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
    IsHolderCurve r α f ∧ A = enclosedArea r f}

/-- Global maximizer of the planar Hölder isoperimetric problem at parameters `(r, α)`. -/
def IsHolderMaximizer (r α : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsHolderCurve r α f ∧
    ∀ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
      IsHolderCurve r α g → enclosedArea r g ≤ enclosedArea r f

/-! ### Pillar 1A: Planar vectors, circle path metric, and zero Lebesgue measure of Hölder images -/

private noncomputable def circlePt (r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (r * Real.cos t) (r * Real.sin t)

private noncomputable def toComplexVec (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨v.ofLp 0, v.ofLp 1⟩

private noncomputable def ofComplexVec (w : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  planeVec w.re w.im

private noncomputable def arcDist (t s : ℝ) : ℝ :=
  Real.pi - |((t - s) - 2 * Real.pi * (⌊(t - s) / (2 * Real.pi)⌋ : ℝ)) - Real.pi|

private noncomputable def loopToCircle (r : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : circleOfRadius r) : EuclideanSpace ℝ (Fin 2) :=
  F (Complex.arg ⟨x.1.ofLp 0, x.1.ofLp 1⟩)

private noncomputable def complexLoopToCircle (r : ℝ) (F : ℝ → ℂ)
    (x : circleOfRadius r) : EuclideanSpace ℝ (Fin 2) :=
  loopToCircle r (fun t => ofComplexVec (F t)) x

private lemma planeVec_ofLp_zero (x y : ℝ) : (planeVec x y).ofLp 0 = x := rfl

private lemma planeVec_ofLp_one (x y : ℝ) : (planeVec x y).ofLp 1 = y := rfl

private lemma euclid2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euclid2_eq_planeVec (v : EuclideanSpace ℝ (Fin 2)) :
    planeVec (v.ofLp 0) (v.ofLp 1) = v :=
  euclid2_ext rfl rfl

private lemma euclid2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma euclid2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    @inner ℝ _ _ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]
  ring

private lemma planeVec_norm_sq (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 :=
  euclid2_norm_sq (planeVec x y)

private lemma planeVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planeVec x₁ y₁ - planeVec x₂ y₂ = planeVec (x₁ - x₂) (y₁ - y₂) :=
  euclid2_ext rfl rfl

private lemma planeVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    planeVec x₁ y₁ + planeVec x₂ y₂ = planeVec (x₁ + x₂) (y₁ + y₂) :=
  euclid2_ext rfl rfl

private lemma planeVec_smul (a x y : ℝ) :
    a • planeVec x y = planeVec (a * x) (a * y) :=
  euclid2_ext rfl rfl

private lemma planeVec_zero : planeVec 0 0 = 0 :=
  euclid2_ext rfl rfl

private lemma planeVec_continuous :
    Continuous (fun p : ℝ × ℝ => planeVec p.1 p.2) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma ofLp_continuous (i : Fin 2) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) :=
  (EuclideanSpace.proj i).continuous

private lemma toComplexVec_ofComplexVec (w : ℂ) : toComplexVec (ofComplexVec w) = w := by
  cases w
  rfl

private lemma ofComplexVec_toComplexVec (v : EuclideanSpace ℝ (Fin 2)) :
    ofComplexVec (toComplexVec v) = v :=
  euclid2_eq_planeVec v

private lemma toComplexVec_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖toComplexVec v‖ = ‖v‖ := by
  have hsq : ‖toComplexVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, euclid2_norm_sq]
    change v.ofLp 0 * v.ofLp 0 + v.ofLp 1 * v.ofLp 1 = _
    ring
  nlinarith [norm_nonneg (toComplexVec v), norm_nonneg v]

private lemma ofComplexVec_norm (w : ℂ) : ‖ofComplexVec w‖ = ‖w‖ := by
  rw [← toComplexVec_norm, toComplexVec_ofComplexVec]

private lemma toComplexVec_add (u v : EuclideanSpace ℝ (Fin 2)) :
    toComplexVec (u + v) = toComplexVec u + toComplexVec v :=
  Complex.ext rfl rfl

private lemma toComplexVec_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    toComplexVec (u - v) = toComplexVec u - toComplexVec v :=
  Complex.ext rfl rfl

private lemma toComplexVec_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    toComplexVec (a • v) = (a : ℂ) * toComplexVec v := by
  apply Complex.ext <;> simp [toComplexVec]

private lemma toComplexVec_continuous : Continuous toComplexVec := by
  have h : toComplexVec = fun v => ((v.ofLp 0 : ℂ) + (v.ofLp 1 : ℂ) * Complex.I) := by
    funext v
    apply Complex.ext <;> simp [toComplexVec]
  rw [h]
  exact (Complex.continuous_ofReal.comp (ofLp_continuous 0)).add
    ((Complex.continuous_ofReal.comp (ofLp_continuous 1)).mul continuous_const)

private lemma ofComplexVec_continuous : Continuous ofComplexVec :=
  planeVec_continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im)

private lemma unitVec_norm (t : ℝ) : ‖planeVec (Real.cos t) (Real.sin t)‖ = 1 := by
  have h : ‖planeVec (Real.cos t) (Real.sin t)‖ ^ 2 = 1 := by
    rw [planeVec_norm_sq, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planeVec (Real.cos t) (Real.sin t))]

private lemma toComplexVec_circlePt (r t : ℝ) :
    toComplexVec (circlePt r t) = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp [toComplexVec, circlePt, planeVec, Complex.exp_mul_I, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]

private lemma circlePt_mem {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    circlePt r t ∈ circleOfRadius r := by
  change ‖circlePt r t‖ = r
  have h : ‖circlePt r t‖ ^ 2 = r ^ 2 := by
    rw [circlePt, planeVec_norm_sq]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (circlePt r t)]

private noncomputable def circleMk {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : circleOfRadius r :=
  ⟨circlePt r t, circlePt_mem hr t⟩

private lemma circlePt_periodic (r : ℝ) : Function.Periodic (circlePt r) (2 * Real.pi) := by
  intro t
  simp only [circlePt, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma circleMk_periodic {r : ℝ} (hr : 0 ≤ r) :
    Function.Periodic (circleMk hr) (2 * Real.pi) := fun t =>
  Subtype.ext (circlePt_periodic r t)

private lemma circlePt_arg_self {r : ℝ} (_hr : 0 < r) (x : circleOfRadius r) :
    circlePt r (Complex.arg (toComplexVec x.1)) = x.1 := by
  have hnorm : ‖toComplexVec x.1‖ = r := by rw [toComplexVec_norm]; exact x.2
  have h1 := Complex.norm_mul_cos_arg (toComplexVec x.1)
  have h2 := Complex.norm_mul_sin_arg (toComplexVec x.1)
  rw [hnorm] at h1 h2
  exact euclid2_ext h1 h2

private lemma circleMk_surjective {r : ℝ} (hr : 0 < r) :
    Function.Surjective (circleMk hr.le) := fun x =>
  ⟨Complex.arg (toComplexVec x.1), Subtype.ext (circlePt_arg_self hr x)⟩

private lemma circleMk_continuous {r : ℝ} (hr : 0 ≤ r) :
    Continuous (circleMk hr) :=
  Continuous.subtype_mk
    (planeVec_continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin)))
    (circlePt_mem hr)

private lemma circlePt_eq_iff {r : ℝ} (hr : 0 < r) (t s : ℝ) :
    circlePt r t = circlePt r s ↔ ∃ k : ℤ, t - s = 2 * Real.pi * (k : ℝ) := by
  constructor
  · intro h
    have hc : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((s : ℂ) * Complex.I) := by
      have h1 := congrArg toComplexVec h
      rw [toComplexVec_circlePt, toComplexVec_circlePt] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1
    rw [Complex.exp_eq_exp_iff_exists_int] at hc
    rcases hc with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    have him' : t = s + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using him
    linarith
  · rintro ⟨k, hk⟩
    have ht : t = s + k * (2 * Real.pi) := by linarith
    rw [ht]
    exact (circlePt_periodic r).int_mul k s

private lemma circlePathDist_nonneg {r : ℝ} (hr : 0 ≤ r) (x y : circleOfRadius r) :
    0 ≤ circlePathDist r x y :=
  mul_nonneg hr (InnerProductGeometry.angle_nonneg x.1 y.1)

private lemma circlePathDist_symm (r : ℝ) (x y : circleOfRadius r) :
    circlePathDist r x y = circlePathDist r y x := by
  rw [circlePathDist, circlePathDist, InnerProductGeometry.angle_comm]

private lemma circlePathDist_self {r : ℝ} (x : circleOfRadius r) :
    circlePathDist r x x = 0 := by
  by_cases hx : x.1 = 0
  · have hr0 : r = 0 := by have := x.2; simpa [hx] using this.symm
    simp [circlePathDist, hr0]
  · rw [circlePathDist, InnerProductGeometry.angle_self hx, mul_zero]

private lemma circlePathDist_eq_zero_iff {r : ℝ} (hr : 0 < r) (x y : circleOfRadius r) :
    circlePathDist r x y = 0 ↔ x = y := by
  have hx : x.1 ≠ 0 := fun h => by have := x.2; simp [circleOfRadius, h] at this; linarith
  have hy : y.1 ≠ 0 := fun h => by have := y.2; simp [circleOfRadius, h] at this; linarith
  rw [circlePathDist, mul_eq_zero, or_iff_right hr.ne',
    InnerProductGeometry.angle_eq_zero_iff]
  constructor
  · rintro ⟨_, a, ha, hya⟩
    apply Subtype.ext
    have hn : ‖y.1‖ = a * ‖x.1‖ := by rw [hya, norm_smul, Real.norm_of_nonneg ha.le]
    have hx1 : ‖x.1‖ = r := x.2
    have hy1 : ‖y.1‖ = r := y.2
    have ha1 : a = 1 := by nlinarith
    rw [hya, ha1, one_smul]
  · rintro rfl
    exact ⟨hx, 1, one_pos, (one_smul ℝ x.1).symm⟩

private lemma circlePathDist_le_pi_mul {r : ℝ} (hr : 0 ≤ r) (x y : circleOfRadius r) :
    circlePathDist r x y ≤ Real.pi * r := by
  rw [circlePathDist, mul_comm]
  exact mul_le_mul_of_nonneg_right (InnerProductGeometry.angle_le_pi x.1 y.1) hr

private lemma arcMod_bounds (d : ℝ) :
    0 ≤ d - 2 * Real.pi * (⌊d / (2 * Real.pi)⌋ : ℝ) ∧
      d - 2 * Real.pi * (⌊d / (2 * Real.pi)⌋ : ℝ) < 2 * Real.pi := by
  have h2p : 0 < 2 * Real.pi := by positivity
  have h1 : (⌊d / (2 * Real.pi)⌋ : ℝ) ≤ d / (2 * Real.pi) := Int.floor_le _
  have h2 : d / (2 * Real.pi) < (⌊d / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := (le_div_iff₀ h2p).1 h1; linarith
  · have := (div_lt_iff₀ h2p).1 h2; linarith

private lemma arcDist_nonneg (t s : ℝ) : 0 ≤ arcDist t s := by
  obtain ⟨h1, h2⟩ := arcMod_bounds (t - s)
  rw [arcDist, sub_nonneg, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma arcDist_le_pi (t s : ℝ) : arcDist t s ≤ Real.pi := by
  rw [arcDist]
  linarith [abs_nonneg (((t - s) - 2 * Real.pi * (⌊(t - s) / (2 * Real.pi)⌋ : ℝ)) - Real.pi)]

private lemma arcDist_cos (t s : ℝ) : Real.cos (arcDist t s) = Real.cos (t - s) := by
  set k : ℤ := ⌊(t - s) / (2 * Real.pi)⌋
  set u : ℝ := (t - s) - 2 * Real.pi * (k : ℝ)
  have hcosu : Real.cos u = Real.cos (t - s) := by
    have hu : u = (t - s) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [hu, Real.cos_add_int_mul_two_pi]
  change Real.cos (Real.pi - |u - Real.pi|) = Real.cos (t - s)
  rw [Real.cos_pi_sub, Real.cos_abs, Real.cos_sub_pi, neg_neg, hcosu]

private lemma circlePathDist_circleMk {r : ℝ} (hr : 0 < r) (t s : ℝ) :
    circlePathDist r (circleMk hr.le t) (circleMk hr.le s) = r * arcDist t s := by
  rw [circlePathDist, InnerProductGeometry.angle, euclid2_inner]
  have hn1 : ‖(circleMk hr.le t).1‖ = r := (circleMk hr.le t).2
  have hn2 : ‖(circleMk hr.le s).1‖ = r := (circleMk hr.le s).2
  rw [hn1, hn2]
  change r * Real.arccos
    ((r * Real.cos t * (r * Real.cos s) + r * Real.sin t * (r * Real.sin s)) / (r * r)) = _
  have hq : (r * Real.cos t * (r * Real.cos s) + r * Real.sin t * (r * Real.sin s)) / (r * r) =
      Real.cos (arcDist t s) := by
    rw [arcDist_cos, Real.cos_sub]
    field_simp
  rw [hq, Real.arccos_cos (arcDist_nonneg t s) (arcDist_le_pi t s)]

private lemma arcDist_symm (t s : ℝ) : arcDist t s = arcDist s t := by
  have h1 := circlePathDist_circleMk one_pos t s
  have h2 := circlePathDist_circleMk one_pos s t
  rw [circlePathDist_symm] at h1
  linarith

private lemma arcDist_eq_iff (t s : ℝ) :
    ∃ k : ℤ, |t - s - 2 * Real.pi * (k : ℝ)| = arcDist t s := by
  set k : ℤ := ⌊(t - s) / (2 * Real.pi)⌋
  set u : ℝ := (t - s) - 2 * Real.pi * (k : ℝ)
  obtain ⟨h1, h2⟩ := arcMod_bounds (t - s)
  by_cases hup : u ≤ Real.pi
  · refine ⟨k, ?_⟩
    change |u| = Real.pi - |u - Real.pi|
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith)]
    ring
  · refine ⟨k + 1, ?_⟩
    push_cast
    have heq : t - s - 2 * Real.pi * ((k : ℝ) + 1) = u - 2 * Real.pi := by ring
    rw [heq]
    change |u - 2 * Real.pi| = Real.pi - |u - Real.pi|
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    ring

private lemma arcDist_le_of_int (t s : ℝ) (m : ℤ) :
    arcDist t s ≤ |t - s - 2 * Real.pi * (m : ℝ)| := by
  have h1 : Real.cos (arcDist t s) = Real.cos |t - s - 2 * Real.pi * (m : ℝ)| := by
    rw [Real.cos_abs, arcDist_cos]
    have : t - s - 2 * Real.pi * (m : ℝ) = (t - s) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  by_cases hlt : Real.pi ≤ |t - s - 2 * Real.pi * (m : ℝ)|
  · exact (arcDist_le_pi t s).trans hlt
  · have hmem : |t - s - 2 * Real.pi * (m : ℝ)| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, le_of_not_ge hlt⟩
    have heq : arcDist t s = |t - s - 2 * Real.pi * (m : ℝ)| := by
      rw [← Real.arccos_cos (arcDist_nonneg t s) (arcDist_le_pi t s), h1,
        Real.arccos_cos hmem.1 hmem.2]
    exact heq.le

private lemma arcDist_le_abs (t s : ℝ) : arcDist t s ≤ |t - s| := by
  simpa using arcDist_le_of_int t s 0

private lemma arcDist_add_of_mem {h : ℝ} (hh : h ∈ Set.Icc 0 Real.pi) (t : ℝ) :
    arcDist (t + h) t = h := by
  have hc : Real.cos (arcDist (t + h) t) = Real.cos h := by
    rw [arcDist_cos, add_sub_cancel_left]
  rw [← Real.arccos_cos (arcDist_nonneg (t + h) t) (arcDist_le_pi (t + h) t), hc,
    Real.arccos_cos hh.1 hh.2]

private lemma arcDist_sin_half (t s : ℝ) :
    Real.sin (arcDist t s / 2) = |Real.sin ((t - s) / 2)| := by
  have hnn : 0 ≤ Real.sin (arcDist t s / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [arcDist_nonneg t s],
      by linarith [arcDist_le_pi t s, Real.pi_pos]⟩
  have hsq : Real.sin (arcDist t s / 2) ^ 2 = |Real.sin ((t - s) / 2)| ^ 2 := by
    rw [sq_abs, Real.sin_sq, Real.sin_sq]
    have h1 : Real.cos (arcDist t s) = 2 * Real.cos (arcDist t s / 2) ^ 2 - 1 := by
      simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul (arcDist t s / 2)
    have h2 : Real.cos (t - s) = 2 * Real.cos ((t - s) / 2) ^ 2 - 1 := by
      simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul ((t - s) / 2)
    linarith [arcDist_cos t s]
  nlinarith [abs_nonneg (Real.sin ((t - s) / 2))]

private lemma circlePathDist_triangle {r : ℝ} (hr : 0 ≤ r) (x y z : circleOfRadius r) :
    circlePathDist r x z ≤ circlePathDist r x y + circlePathDist r y z := by
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp [circlePathDist]
  · obtain ⟨t₁, rfl⟩ := circleMk_surjective hrp x
    obtain ⟨t₂, rfl⟩ := circleMk_surjective hrp y
    obtain ⟨t₃, rfl⟩ := circleMk_surjective hrp z
    simp only [circlePathDist_circleMk hrp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hrp.le
    obtain ⟨k₁, hk₁⟩ := arcDist_eq_iff t₁ t₂
    obtain ⟨k₂, hk₂⟩ := arcDist_eq_iff t₂ t₃
    have hshift : arcDist t₁ t₃ = arcDist (t₁ - 2 * Real.pi * ((k₁ + k₂ : ℤ) : ℝ)) t₃ := by
      have : circleMk hrp.le t₁ = circleMk hrp.le (t₁ - 2 * Real.pi * ((k₁ + k₂ : ℤ) : ℝ)) := by
        have hp := ((circleMk_periodic hrp.le).int_mul (-(k₁ + k₂)) t₁).symm
        rwa [show t₁ + (-(k₁ + k₂) : ℤ) * (2 * Real.pi) =
          t₁ - 2 * Real.pi * ((k₁ + k₂ : ℤ) : ℝ) by push_cast; ring] at hp
      exact mul_left_cancel₀ hrp.ne' (by
        rw [← circlePathDist_circleMk hrp, ← circlePathDist_circleMk hrp, this])
    rw [hshift, ← hk₁, ← hk₂]
    refine (arcDist_le_abs _ _).trans ?_
    rw [show t₁ - 2 * Real.pi * ((k₁ + k₂ : ℤ) : ℝ) - t₃ =
      (t₁ - t₂ - 2 * Real.pi * (k₁ : ℝ)) + (t₂ - t₃ - 2 * Real.pi * (k₂ : ℝ)) by
      push_cast; ring]
    exact abs_add_le _ _

private lemma loopToCircle_circleMk {r : ℝ} (hr : 0 < r)
    {F : ℝ → EuclideanSpace ℝ (Fin 2)} (hper : Function.Periodic F (2 * Real.pi)) (t : ℝ) :
    loopToCircle r F (circleMk hr.le t) = F t := by
  have heq : circlePt r (Complex.arg (toComplexVec (circleMk hr.le t).1)) = circlePt r t :=
    circlePt_arg_self hr (circleMk hr.le t)
  obtain ⟨k, hk⟩ := (circlePt_eq_iff hr _ _).1 heq
  change F (Complex.arg (toComplexVec (circleMk hr.le t).1)) = F t
  have harg : Complex.arg (toComplexVec (circleMk hr.le t).1) = t + k * (2 * Real.pi) := by
    linarith
  rw [harg]
  exact hper.int_mul k t

private lemma complexLoopToCircle_circleMk {r : ℝ} (hr : 0 < r)
    {F : ℝ → ℂ} (hper : Function.Periodic F (2 * Real.pi)) (t : ℝ) :
    toComplexVec (complexLoopToCircle r F (circleMk hr.le t)) = F t := by
  have hp : Function.Periodic (fun s => ofComplexVec (F s)) (2 * Real.pi) := fun s =>
    congrArg ofComplexVec (hper s)
  rw [complexLoopToCircle, loopToCircle_circleMk hr hp, toComplexVec_ofComplexVec]

private lemma isHolderCurve_iff_shift {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) :
    IsHolderCurve r α f ↔
      ∀ (t h : ℝ), h ∈ Set.Ioc 0 Real.pi →
        ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ≤ (r * h) ^ α := by
  constructor
  · intro hf t h hh
    have h1 := hf (circleMk hr.le (t + h)) (circleMk hr.le t)
    rw [circlePathDist_circleMk hr, arcDist_add_of_mem ⟨hh.1.le, hh.2⟩] at h1
    exact h1
  · intro hsh x y
    obtain ⟨t, rfl⟩ := circleMk_surjective hr x
    obtain ⟨s, rfl⟩ := circleMk_surjective hr y
    rw [circlePathDist_circleMk hr]
    obtain ⟨k, hk⟩ := arcDist_eq_iff t s
    set h := arcDist t s
    by_cases hh0 : h = 0
    · have hts : t - s = 2 * Real.pi * (k : ℝ) := by
        have := abs_eq_zero.1 (hk.trans hh0); linarith
      have hmk : circleMk hr.le t = circleMk hr.le s :=
        Subtype.ext ((circlePt_eq_iff hr t s).2 ⟨k, hts⟩)
      rw [hmk, sub_self, norm_zero, hh0, mul_zero, Real.zero_rpow hα.ne']
    · have hhpos : 0 < h := lt_of_le_of_ne (arcDist_nonneg t s) (Ne.symm hh0)
      have hhmem : h ∈ Set.Ioc 0 Real.pi := ⟨hhpos, arcDist_le_pi t s⟩
      rcases eq_or_eq_neg_of_abs_eq hk with hcase | hcase
      · have ht : circleMk hr.le t = circleMk hr.le (s + h) :=
          Subtype.ext ((circlePt_eq_iff hr t (s + h)).2 ⟨k, by linarith⟩)
        rw [ht]
        exact hsh s h hhmem
      · have hs : circleMk hr.le s = circleMk hr.le (t + h) :=
          Subtype.ext ((circlePt_eq_iff hr s (t + h)).2 ⟨-k, by push_cast; linarith⟩)
        rw [hs, norm_sub_rev]
        exact hsh t h hhmem

private lemma circlePathDist_le_norm_mul {r : ℝ} (hr : 0 < r) (x y : circleOfRadius r) :
    circlePathDist r x y ≤ (Real.pi / 2) * ‖x.1 - y.1‖ := by
  obtain ⟨t, rfl⟩ := circleMk_surjective hr x
  obtain ⟨s, rfl⟩ := circleMk_surjective hr y
  rw [circlePathDist_circleMk hr]
  set θ := arcDist t s
  have hθ0 : 0 ≤ θ := arcDist_nonneg t s
  have hθpi : θ ≤ Real.pi := arcDist_le_pi t s
  have hnorm : ‖(circleMk hr.le t).1 - (circleMk hr.le s).1‖ = 2 * r * Real.sin (θ / 2) := by
    have hsq : ‖(circleMk hr.le t).1 - (circleMk hr.le s).1‖ ^ 2 =
        (2 * r * Real.sin (θ / 2)) ^ 2 := by
      change ‖circlePt r t - circlePt r s‖ ^ 2 = _
      rw [circlePt, circlePt, planeVec_sub, planeVec_norm_sq, mul_pow, mul_pow, Real.sin_sq]
      have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this; exact this
      have hcs : Real.cos t * Real.cos s + Real.sin t * Real.sin s = Real.cos θ := by
        rw [arcDist_cos, Real.cos_sub]
      have h1 := Real.cos_sq_add_sin_sq t
      have h2 := Real.cos_sq_add_sin_sq s
      nlinarith [sq_nonneg r]
    have hnn : 0 ≤ 2 * r * Real.sin (θ / 2) :=
      mul_nonneg (by positivity) (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    nlinarith [norm_nonneg ((circleMk hr.le t).1 - (circleMk hr.le s).1)]
  rw [hnorm]
  have hjordan : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hjordan (mul_nonneg (Real.pi_pos.le) hr.le)
  have hlhs : Real.pi * r * (2 / Real.pi * (θ / 2)) = r * θ := by
    field_simp
  have hrhs : Real.pi * r * Real.sin (θ / 2) = Real.pi / 2 * (2 * r * Real.sin (θ / 2)) := by
    ring
  linarith

private lemma holder_continuous {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hc : 0 < Real.pi / 2 := by positivity
  refine ⟨(ε ^ (1 / α)) / (Real.pi / 2), by positivity, fun y hy => ?_⟩
  have hdist : ‖y.1 - x.1‖ < ε ^ (1 / α) / (Real.pi / 2) := hy
  have hcp : circlePathDist r y x < ε ^ (1 / α) :=
    (circlePathDist_le_norm_mul hr y x).trans_lt (by
      have := (lt_div_iff₀' hc).1 hdist; linarith)
  have hrp : circlePathDist r y x ^ α < ε := by
    calc circlePathDist r y x ^ α
        < (ε ^ (1 / α)) ^ α :=
          Real.rpow_lt_rpow (circlePathDist_nonneg hr.le y x) hcp hα
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  exact (hf y x).trans_lt hrp

private lemma holder_range_volume_zero {r α : ℝ} (hr : 0 < r) (hα : 1 / 2 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    MeasureTheory.volume (Set.range f) = 0 := by
  have hα0 : 0 < α := by linarith
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have htend : Filter.Tendsto
      (fun N : ℕ => Real.pi * (Real.pi * r) ^ (2 * α) * ((N : ℝ) ^ (1 - 2 * α)))
      Filter.atTop (nhds 0) := by
    have hpos : 0 < 2 * α - 1 := by linarith
    have h2 := ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop).const_mul
      (Real.pi * (Real.pi * r) ^ (2 * α))
    rw [mul_zero] at h2
    exact h2.congr fun _ => by
      simp only [Function.comp_apply, show -(2 * α - 1) = 1 - 2 * α by ring]
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (ε : ℝ) (by exact_mod_cast hε)
  set N : ℕ := max N₀ 1
  have hNp : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_right N₀ 1)
  have hNpr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNp
  set rad : ℝ := (Real.pi * r / (N : ℝ)) ^ α
  have hcov : Set.range f ⊆ ⋃ j : Fin N,
      Metric.closedBall (f (circleMk hr.le ((2 * (j.val : ℝ) + 1) * Real.pi / (N : ℝ)))) rad := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := circleMk_surjective hr x
    set u := t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ)
    obtain ⟨hu0, hu2⟩ := arcMod_bounds t
    set m : ℕ := ⌊u * (N : ℝ) / (2 * Real.pi)⌋₊
    have h2p : 0 < 2 * Real.pi := by positivity
    have hmlt : m < N := by
      have hlt : u * (N : ℝ) / (2 * Real.pi) < (N : ℝ) := by
        rw [div_lt_iff₀ h2p]; nlinarith
      by_cases hu_z : u = 0
      · simp [m, hu_z, hNp]
      · exact Nat.floor_lt (by positivity) |>.2 hlt
    refine Set.mem_iUnion.2 ⟨⟨m, hmlt⟩, Metric.mem_closedBall.2 ?_⟩
    set c : ℝ := (2 * (m : ℝ) + 1) * Real.pi / (N : ℝ)
    have hm1 : (m : ℝ) ≤ u * (N : ℝ) / (2 * Real.pi) := Nat.floor_le (by positivity)
    have hm2 : u * (N : ℝ) / (2 * Real.pi) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have huc : |u - c| ≤ Real.pi / (N : ℝ) := by
      have ha : (m : ℝ) * (2 * Real.pi) ≤ u * (N : ℝ) := (le_div_iff₀ h2p).1 hm1
      have hb : u * (N : ℝ) < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2p).1 hm2
      have hcN : c * (N : ℝ) = (2 * (m : ℝ) + 1) * Real.pi := div_mul_cancel₀ _ hNpr.ne'
      have hpN : Real.pi / (N : ℝ) * (N : ℝ) = Real.pi := div_mul_cancel₀ _ hNpr.ne'
      rw [abs_le]
      exact ⟨(mul_le_mul_iff_left₀ hNpr).1 (by linarith),
        (mul_le_mul_iff_left₀ hNpr).1 (by linarith)⟩
    have hmk : circleMk hr.le t = circleMk hr.le u :=
      Subtype.ext ((circlePt_eq_iff hr t u).2 ⟨⌊t / (2 * Real.pi)⌋, by simp [u]⟩)
    rw [dist_eq_norm, hmk]
    calc ‖f (circleMk hr.le u) - f (circleMk hr.le c)‖
        ≤ circlePathDist r (circleMk hr.le u) (circleMk hr.le c) ^ α := hf _ _
      _ = (r * arcDist u c) ^ α := by rw [circlePathDist_circleMk hr]
      _ ≤ (Real.pi * r / (N : ℝ)) ^ α := by
          refine Real.rpow_le_rpow (mul_nonneg hr.le (arcDist_nonneg u c)) ?_ hα0.le
          calc r * arcDist u c ≤ r * |u - c| :=
                mul_le_mul_of_nonneg_left (arcDist_le_abs u c) hr.le
            _ ≤ r * (Real.pi / (N : ℝ)) := mul_le_mul_of_nonneg_left huc hr.le
            _ = Real.pi * r / (N : ℝ) := by ring
  calc MeasureTheory.volume (Set.range f)
      ≤ MeasureTheory.volume (⋃ j : Fin N, Metric.closedBall
          (f (circleMk hr.le ((2 * (j.val : ℝ) + 1) * Real.pi / (N : ℝ)))) rad) :=
        MeasureTheory.measure_mono hcov
    _ ≤ ∑ j : Fin N, MeasureTheory.volume (Metric.closedBall
          (f (circleMk hr.le ((2 * (j.val : ℝ) + 1) * Real.pi / (N : ℝ)))) rad) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ = ENNReal.ofReal (Real.pi * (Real.pi * r) ^ (2 * α) * (N : ℝ) ^ (1 - 2 * α)) := by
        have hrad : 0 ≤ rad := by positivity
        have hcb : ∀ p : EuclideanSpace ℝ (Fin 2),
            MeasureTheory.volume (Metric.closedBall p rad) =
              ENNReal.ofReal (Real.pi * rad ^ 2) := fun p => by
          rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hrad,
            ← ENNReal.ofReal_mul' Real.pi_pos.le, mul_comm]
        simp only [hcb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        congr 1
        have hsq : rad ^ 2 = (Real.pi * r) ^ (2 * α) * (N : ℝ) ^ (-(2 * α)) := by
          rw [show rad ^ 2 = (Real.pi * r / (N : ℝ)) ^ (2 * α) by
            rw [← Real.rpow_natCast rad 2, ← Real.rpow_mul (by positivity)]; congr 1; ring,
            Real.div_rpow (by positivity) hNpr.le, div_eq_mul_inv, Real.rpow_neg hNpr.le]
        have hpow : (N : ℝ) * (N : ℝ) ^ (-(2 * α)) = (N : ℝ) ^ (1 - 2 * α) := by
          rw [show (N : ℝ) * (N : ℝ) ^ (-(2 * α)) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 * α)) by
            rw [Real.rpow_one], ← Real.rpow_add hNpr, ← sub_eq_add_neg]
        rw [hsq]
        linear_combination Real.pi * (Real.pi * r) ^ (2 * α) * hpow
    _ ≤ 0 + ε := by
        rw [zero_add]
        have hlt := hN₀ N (le_max_left N₀ 1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        calc ENNReal.ofReal (Real.pi * (Real.pi * r) ^ (2 * α) * (N : ℝ) ^ (1 - 2 * α))
            ≤ ENNReal.ofReal (ε.toReal) := ENNReal.ofReal_le_ofReal (by
              exact hlt.le)
          _ ≤ ε := ENNReal.ofReal_coe_nnreal.le

private lemma ae_notMem {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {s : Set α} (hs : μ s = 0) : ∀ᵐ x ∂μ, x ∉ s :=
  MeasureTheory.compl_mem_ae_iff.2 hs

/-! ### Pillar 1B: Topological winding number, angular lifts, homotopy, and polygonal shoelace -/

private def IsComplexLift (a b : ℝ) (γ : ℝ → ℂ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc a b) ∧
    ∀ t ∈ Set.Icc a b, γ t = (‖γ t‖ : ℂ) * Complex.exp ((φ t : ℂ) * Complex.I)

private lemma complex_div_re_pos {u v : ℂ} (hu : u ≠ 0) (h : ‖v - u‖ < ‖u‖) :
    0 < (v / u).re := by
  have h1 : ‖v / u - 1‖ < 1 := by
    have heq : v / u - 1 = (v - u) / u := by field_simp
    rw [heq, norm_div]
    exact (div_lt_one (norm_pos_iff.2 hu)).2 h
  have h2 : |(v / u - 1).re| ≤ ‖v / u - 1‖ := Complex.abs_re_le_norm _
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith [(abs_le.1 h2).1]

private lemma complex_step_exp {u v : ℂ} (hu : u ≠ 0) (_hv : v ≠ 0) {θ : ℝ}
    (huθ : u = (‖u‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    v = (‖v‖ : ℂ) * Complex.exp (((θ + Complex.arg (v / u) : ℝ) : ℂ) * Complex.I) := by
  have hvu : (‖v / u‖ : ℂ) * Complex.exp ((Complex.arg (v / u) : ℂ) * Complex.I) = v / u :=
    Complex.norm_mul_exp_arg_mul_I (v / u)
  have hu_n : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have heu : Complex.exp ((θ : ℂ) * Complex.I) = u / (‖u‖ : ℂ) := by
    rw [eq_div_iff hu_n, mul_comm]; exact huθ.symm
  push_cast
  rw [add_mul, Complex.exp_add, heu]
  rw [norm_div, Complex.ofReal_div] at hvu
  symm
  calc (‖v‖ : ℂ) * (u / (‖u‖ : ℂ) * Complex.exp ((Complex.arg (v / u) : ℂ) * Complex.I))
      = u * ((‖v‖ : ℂ) / (‖u‖ : ℂ) * Complex.exp ((Complex.arg (v / u) : ℂ) * Complex.I)) := by
        ring
    _ = u * (v / u) := by rw [hvu]
    _ = v := mul_div_cancel₀ v hu

private lemma glue_continuousOn_Icc {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) {ψ : ℝ → ℝ}
    (h1 : ContinuousOn ψ (Set.Icc a c)) (h2 : ContinuousOn ψ (Set.Icc c d)) :
    ContinuousOn ψ (Set.Icc a d) := by
  intro t ht
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · exact (h1 t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Set.Iio c, isOpen_Iio, hlt, fun w hw => ⟨hw.2.1, hw.1.le⟩⟩)
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases Metric.tendsto_nhdsWithin_nhds.1 (h1 t ⟨hac, le_rfl⟩) ε hε with ⟨δ₁, hδ₁, h₁⟩
    rcases Metric.tendsto_nhdsWithin_nhds.1 (h2 t ⟨le_rfl, hcd⟩) ε hε with ⟨δ₂, hδ₂, h₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw hwd => ?_⟩
    by_cases hwc : w ≤ t
    · exact h₁ ⟨hw.1, hwc⟩ (lt_of_lt_of_le hwd (min_le_left _ _))
    · exact h₂ ⟨(not_le.1 hwc).le, hw.2⟩ (lt_of_lt_of_le hwd (min_le_right _ _))
  · exact (h2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
      ⟨Set.Ioi c, isOpen_Ioi, hgt, fun w hw => ⟨hw.1.le, hw.2.2⟩⟩)

private lemma exists_complexLift {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Set.Icc a b)) (hnz : ∀ t ∈ Set.Icc a b, γ t ≠ 0) :
    ∃ φ : ℝ → ℝ, IsComplexLift a b γ φ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hγ.norm
  have hδ : 0 < ‖γ t₀‖ := norm_pos_iff.2 (hnz t₀ ht₀)
  rcases Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hγ)
      _ hδ with ⟨η, hη, hclose⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
  have hNp : 0 < N := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    linarith [div_nonneg (sub_nonneg.2 hab) hη.le]
  have hNpr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNp
  set step : ℝ := (b - a) / (N : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.2 hab) hNpr.le
  have hstep_lt : step < η :=
    (div_lt_iff₀ hNpr).2 (by linarith [(div_lt_iff₀ hη).1 hN])
  have hind : ∀ k : ℕ, k ≤ N → ∃ φ : ℝ → ℝ, IsComplexLift a (a + (k : ℝ) * step) γ φ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Complex.arg (γ a), ⟨continuousOn_const, fun t ht => ?_⟩⟩
      simp only [Nat.cast_zero, zero_mul, add_zero] at ht
      rw [show t = a from le_antisymm ht.2 ht.1]
      exact (Complex.norm_mul_exp_arg_mul_I (γ a)).symm
    | succ k ih =>
      intro hk
      obtain ⟨φ₀, hφ₀c, hφ₀e⟩ := ih (Nat.le_of_succ_le hk)
      set c : ℝ := a + (k : ℝ) * step
      set d : ℝ := a + ((k + 1 : ℕ) : ℝ) * step
      have hac : a ≤ c := by linarith [mul_nonneg (Nat.cast_nonneg k) hstep_nn]
      have hcd : c ≤ d := by simp only [c, d]; push_cast; linarith
      have hdb : d ≤ b := by
        calc a + ((k + 1 : ℕ) : ℝ) * step ≤ a + (N : ℝ) * step := by
              linarith [mul_le_mul_of_nonneg_right (show ((k + 1 : ℕ) : ℝ) ≤ N from
                Nat.cast_le.2 hk) hstep_nn]
          _ = b := by simp [step, mul_div_cancel₀ _ hNpr.ne']
      have hc_mem : c ∈ Set.Icc a b := ⟨hac, hcd.trans hdb⟩
      set ψ : ℝ → ℝ := fun t => if t ≤ c then φ₀ t else φ₀ c + Complex.arg (γ t / γ c)
      have hsub_c : ContinuousOn (fun t => φ₀ c + Complex.arg (γ t / γ c)) (Set.Icc c d) := by
        refine continuousOn_const.add fun t ht => ?_
        have ht_mem : t ∈ Set.Icc a b := ⟨hac.trans ht.1, ht.2.trans hdb⟩
        have hd : dist t c < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
          have : d - c = step := by simp only [c, d]; push_cast; ring
          linarith [ht.2]
        have hlt : ‖γ t - γ c‖ < ‖γ c‖ :=
          lt_of_lt_of_le (by simpa only [dist_eq_norm] using hclose t ht_mem c hc_mem hd)
            (hmin hc_mem)
        exact ContinuousAt.comp_continuousWithinAt
          (f := fun s : ℝ => γ s / γ c) (g := Complex.arg)
          (Complex.continuousAt_arg (Or.inl (complex_div_re_pos (hnz c hc_mem) hlt)))
          ((hγ.mono (Set.Icc_subset_Icc hac hdb) t ht).div_const (γ c))
      refine ⟨ψ, ⟨glue_continuousOn_Icc hac hcd (hφ₀c.congr fun t ht => if_pos ht.2)
        (hsub_c.congr fun t ht => by
          by_cases htc : t = c
          · subst htc; simp [ψ, div_self (hnz c hc_mem)]
          · exact if_neg fun hle => htc (le_antisymm hle ht.1)), fun t ht => ?_⟩⟩
      by_cases htc : t ≤ c
      · simp only [ψ, if_pos htc]; exact hφ₀e t ⟨ht.1, htc⟩
      · simp only [ψ, if_neg htc]
        exact complex_step_exp (hnz c hc_mem) (hnz t ⟨ht.1, ht.2.trans hdb⟩)
          (hφ₀e c ⟨hac, le_rfl⟩)
  simpa [step, mul_div_cancel₀ _ hNpr.ne'] using hind N le_rfl

private lemma complexLift_diff_const {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℂ}
    (hnz : ∀ t ∈ Set.Icc a b, γ t ≠ 0) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsComplexLift a b γ φ₁) (h₂ : IsComplexLift a b γ φ₂) :
    ∃ k : ℤ, ∀ t ∈ Set.Icc a b, φ₁ t - φ₂ t = 2 * Real.pi * (k : ℝ) := by
  have hint : ∀ t ∈ Set.Icc a b, ∃ k : ℤ, φ₁ t - φ₂ t = 2 * Real.pi * (k : ℝ) := fun t ht => by
    have hn : (‖γ t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hnz t ht))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ hn ((h₁.2 t ht).symm.trans (h₂.2 t ht)))
    refine ⟨k, ?_⟩
    have him : φ₁ t = φ₂ t + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using congrArg Complex.im hk
    linarith
  obtain ⟨k₀, hk₀⟩ := hint a ⟨le_rfl, hab⟩
  refine ⟨k₀, fun t ht => ?_⟩
  set g : ℝ → ℝ := fun s => (φ₁ s - φ₂ s) / (2 * Real.pi)
  have hgc : ContinuousOn g (Set.Icc a b) := (h₁.1.sub h₂.1).div_const _
  have h2p : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hga : g a = (k₀ : ℝ) := by simp [g, hk₀, mul_div_cancel_left₀ _ h2p]
  have hgt : g t = g a := by
    by_contra hne
    obtain ⟨kt, hkt⟩ := hint t ht
    have hgtv : g t = (kt : ℝ) := by simp [g, hkt, mul_div_cancel_left₀ _ h2p]
    rcases lt_or_gt_of_ne (show kt ≠ k₀ from fun h => hne (by rw [hgtv, hga, h])) with hlt | hgt'
    · have hle : (kt : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' ht.1
        (hgc.mono (Set.Icc_subset_Icc_right ht.2))
        (show (kt : ℝ) + 1 / 2 ∈ Set.Icc (g t) (g a) by rw [hgtv, hga]; constructor <;> linarith)
      obtain ⟨ks, hks⟩ := hint s ⟨hs.1, hs.2.trans ht.2⟩
      have hgsv : g s = (ks : ℝ) := by simp [g, hks, mul_div_cancel_left₀ _ h2p]
      have heq : (2 * ks : ℤ) = 2 * kt + 1 := by
        exact_mod_cast (show 2 * (ks : ℝ) = 2 * (kt : ℝ) + 1 by linarith)
      omega
    · have hle : (k₀ : ℝ) + 1 ≤ (kt : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt'
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht.1
        (hgc.mono (Set.Icc_subset_Icc_right ht.2))
        (show (k₀ : ℝ) + 1 / 2 ∈ Set.Icc (g a) (g t) by rw [hgtv, hga]; constructor <;> linarith)
      obtain ⟨ks, hks⟩ := hint s ⟨hs.1, hs.2.trans ht.2⟩
      have hgsv : g s = (ks : ℝ) := by simp [g, hks, mul_div_cancel_left₀ _ h2p]
      have heq : (2 * ks : ℤ) = 2 * k₀ + 1 := by
        exact_mod_cast (show 2 * (ks : ℝ) = 2 * (k₀ : ℝ) + 1 by linarith)
      omega
  exact ((div_eq_iff h2p).1 (hgt.trans hga)).trans (mul_comm _ _)

private def HasLoopWind (γ : ℝ → ℂ) (k : ℤ) : Prop :=
  (∀ t ∈ Set.Icc 0 (2 * Real.pi), γ t ≠ 0) ∧
    γ (2 * Real.pi) = γ 0 ∧
    ∃ φ : ℝ → ℝ, IsComplexLift 0 (2 * Real.pi) γ φ ∧
      φ (2 * Real.pi) - φ 0 = 2 * Real.pi * (k : ℝ)

private noncomputable def loopWind (γ : ℝ → ℂ) : ℤ :=
  @dite ℤ (∃ k : ℤ, HasLoopWind γ k) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

private lemma hasLoopWind_unique {γ : ℝ → ℂ} {k₁ k₂ : ℤ}
    (h₁ : HasLoopWind γ k₁) (h₂ : HasLoopWind γ k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨hnz, _, φ₁, hl₁, he₁⟩
  rcases h₂ with ⟨_, _, φ₂, hl₂, he₂⟩
  obtain ⟨m, hm⟩ := complexLift_diff_const (by positivity) hnz hl₁ hl₂
  have h1 := hm 0 ⟨le_rfl, by positivity⟩
  have h2 := hm (2 * Real.pi) ⟨by positivity, le_rfl⟩
  exact_mod_cast mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne'
    (show 2 * Real.pi * (k₁ : ℝ) = 2 * Real.pi * (k₂ : ℝ) by linarith)

private lemma loopWind_eq_of_has {γ : ℝ → ℂ} {k : ℤ} (hk : HasLoopWind γ k) :
    loopWind γ = k := by
  have hex : ∃ m : ℤ, HasLoopWind γ m := ⟨k, hk⟩
  simp only [loopWind, dif_pos hex]
  exact hasLoopWind_unique (Classical.choose_spec hex) hk

private lemma exists_hasLoopWind {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Set.Icc 0 (2 * Real.pi)))
    (hnz : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ t ≠ 0) (hclosed : γ (2 * Real.pi) = γ 0) :
    HasLoopWind γ (loopWind γ) := by
  have h2p : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨φ, hφ⟩ := exists_complexLift h2p hγ hnz
  have he0 := hφ.2 0 ⟨le_rfl, h2p⟩
  have he1 := hφ.2 (2 * Real.pi) ⟨h2p, le_rfl⟩
  rw [hclosed] at he1
  have hn : (‖γ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hnz 0 ⟨le_rfl, h2p⟩))
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hn (he1.symm.trans he0))
  have hkk : HasLoopWind γ k := ⟨hnz, hclosed, φ, hφ, by
    have him : φ (2 * Real.pi) = φ 0 + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using congrArg Complex.im hk
    linarith⟩
  rwa [loopWind_eq_of_has hkk]

private lemma windingNumber_eq_loopWind {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∉ Set.range f) :
    windingNumber r f z =
      loopWind (fun t => toComplexVec (f (circleMk hr.le t) - z)) := by
  set γ : ℝ → ℂ := fun t => toComplexVec (f (circleMk hr.le t) - z)
  have hiff : ∀ k : ℤ, HasWindingNumber r f z k ↔ HasLoopWind γ k := fun k => by
    have hnz : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ t ≠ 0 := fun t _ h0 => hz ⟨circleMk hr.le t,
      sub_eq_zero.1 (by
        rw [← ofComplexVec_toComplexVec (f (circleMk hr.le t) - z)]
        change ofComplexVec (γ t) = 0; rw [h0]; exact planeVec_zero)⟩
    have hcl : γ (2 * Real.pi) = γ 0 := by
      dsimp only [γ]
      rw [show circleMk hr.le (2 * Real.pi) = circleMk hr.le 0 by
        simpa using circleMk_periodic hr.le 0]
    have hlift : ∀ φ : ℝ → ℝ, IsAngularLift r f z φ ↔ IsComplexLift 0 (2 * Real.pi) γ φ :=
      fun φ => and_congr_right fun _ => ⟨fun h t ht => by
        have hc := congrArg toComplexVec (h t ht (circleMk hr.le t) rfl)
        rw [planeVec_smul] at hc
        refine hc.trans ?_
        rw [toComplexVec_norm]
        apply Complex.ext <;>
          simp [toComplexVec, planeVec, Complex.exp_mul_I, Complex.cos_ofReal_re,
            Complex.sin_ofReal_re],
        fun h t ht x hx => by
          rw [show x = circleMk hr.le t from Subtype.ext hx]
          have hc := congrArg ofComplexVec (h t ht)
          rw [ofComplexVec_toComplexVec, toComplexVec_norm] at hc
          exact hc.trans (by
            apply euclid2_ext <;>
              simp [ofComplexVec, planeVec, Complex.exp_mul_I, Complex.cos_ofReal_re,
                Complex.sin_ofReal_re])⟩
    exact ⟨fun ⟨_, φ, hl, he⟩ => ⟨hnz, hcl, φ, (hlift φ).1 hl, he⟩,
      fun ⟨_, _, φ, hl, he⟩ => ⟨hz, φ, (hlift φ).2 hl, he⟩⟩
  by_cases hex : ∃ k : ℤ, HasWindingNumber r f z k
  · rcases hex with ⟨k, hk⟩
    have hx : ∃ m : ℤ, HasWindingNumber r f z m := ⟨k, hk⟩
    have h1 : windingNumber r f z = k := by
      simp only [windingNumber, dif_pos hx]
      exact hasLoopWind_unique ((hiff _).1 (Classical.choose_spec hx)) ((hiff _).1 hk)
    rw [h1, loopWind_eq_of_has ((hiff k).1 hk)]
  · have hex' : ¬ ∃ k : ℤ, HasLoopWind γ k := fun ⟨k, hk⟩ => hex ⟨k, (hiff k).2 hk⟩
    simp only [windingNumber, loopWind, dif_neg hex, dif_neg hex']

private lemma windingNumber_of_mem_range (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Set.range f) : windingNumber r f z = 0 := by
  have h : ¬ ∃ k : ℤ, HasWindingNumber r f z k := fun ⟨_, hne, _⟩ => hne hz
  simp only [windingNumber, dif_neg h]

private lemma loopWind_close {γ₀ γ₁ : ℝ → ℂ}
    (h₀ : ContinuousOn γ₀ (Set.Icc 0 (2 * Real.pi)))
    (h₁ : ContinuousOn γ₁ (Set.Icc 0 (2 * Real.pi)))
    (h₀cl : γ₀ (2 * Real.pi) = γ₀ 0) (h₁cl : γ₁ (2 * Real.pi) = γ₁ 0)
    (hcl : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ‖γ₁ t - γ₀ t‖ < ‖γ₀ t‖) :
    loopWind γ₁ = loopWind γ₀ := by
  have hnz₀ : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ₀ t ≠ 0 := fun t ht h => by
    have := hcl t ht; rw [h, norm_zero] at this; linarith [norm_nonneg (γ₁ t - 0)]
  have hnz₁ : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ₁ t ≠ 0 := fun t ht h => by
    have := hcl t ht; rw [h, zero_sub, norm_neg] at this; linarith
  rcases exists_hasLoopWind h₀ hnz₀ h₀cl with ⟨_, _, φ₀, hφ₀, he₀⟩
  refine loopWind_eq_of_has ⟨hnz₁, h₁cl, fun t => φ₀ t + Complex.arg (γ₁ t / γ₀ t),
    ⟨hφ₀.1.add fun t ht => ?_, fun t ht =>
      complex_step_exp (hnz₀ t ht) (hnz₁ t ht) (hφ₀.2 t ht)⟩, ?_⟩
  · exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => γ₁ s / γ₀ s) (g := Complex.arg)
      (Complex.continuousAt_arg (Or.inl (complex_div_re_pos (hnz₀ t ht) (hcl t ht))))
      (ContinuousWithinAt.div (h₁ t ht) (h₀ t ht) (hnz₀ t ht))
  · dsimp only; rw [h₀cl, h₁cl]; linarith

private lemma loopWind_homotopy {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hnz : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 (2 * Real.pi), H (s, t) ≠ 0)
    (hcl : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 2 * Real.pi) = H (s, 0)) :
    loopWind (fun t => H (1, t)) = loopWind (fun t => H (0, t)) := by
  set K := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩ hH.norm
  rcases Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hH) _
      (norm_pos_iff.2 (hnz p₀.1 hp₀.1 p₀.2 hp₀.2)) with ⟨η, hη, hclose⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  have hMp : 0 < M := Nat.pos_of_ne_zero fun h => by
    subst h; linarith [div_pos one_pos hη]
  have hMpr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMp
  have hstep : 1 / (M : ℝ) < η := (div_lt_iff₀ hMpr).2 (by linarith [(div_lt_iff₀ hη).1 hM])
  have hind : ∀ k : ℕ, k ≤ M →
      loopWind (fun t => H ((k : ℝ) / (M : ℝ), t)) = loopWind (fun t => H (0, t)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      set s₀ : ℝ := (k : ℝ) / (M : ℝ)
      set s₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (M : ℝ)
      have hs₀ : s₀ ∈ Set.Icc 0 1 :=
        ⟨by positivity, (div_le_one hMpr).2 (Nat.cast_le.2 (Nat.le_of_succ_le hk))⟩
      have hs₁ : s₁ ∈ Set.Icc 0 1 := ⟨by positivity, (div_le_one hMpr).2 (Nat.cast_le.2 hk)⟩
      refine (loopWind_close
        (hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hs₀, ht⟩)
        (hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hs₁, ht⟩)
        (hcl s₀ hs₀) (hcl s₁ hs₁) fun t ht => ?_).trans (ih (Nat.le_of_succ_le hk))
      have hd : dist (s₁, t) (s₀, t) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          show s₁ - s₀ = 1 / (M : ℝ) by simp only [s₀, s₁]; push_cast; ring,
          abs_of_pos (by positivity)]
        exact hstep
      have hcl' : ‖H (s₁, t) - H (s₀, t)‖ < ‖H p₀‖ := by
        simpa only [dist_eq_norm] using hclose (s₁, t) ⟨hs₁, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hd
      exact lt_of_lt_of_le hcl' (hmin ⟨hs₀, ht⟩)
  simpa [div_self hMpr.ne'] using hind M le_rfl

private lemma loopWind_mul_const {γ : ℝ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hγ : ContinuousOn γ (Set.Icc 0 (2 * Real.pi)))
    (hnz : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ t ≠ 0) (hcl : γ (2 * Real.pi) = γ 0) :
    loopWind (fun t => w * γ t) = loopWind γ := by
  rcases exists_hasLoopWind hγ hnz hcl with ⟨_, _, φ, hφ, he⟩
  refine loopWind_eq_of_has ⟨fun t ht => mul_ne_zero hw (hnz t ht), by dsimp only; rw [hcl],
    fun t => φ t + Complex.arg w, ⟨hφ.1.add continuousOn_const, fun t ht => ?_⟩, by linarith⟩
  dsimp only; push_cast
  rw [add_mul, Complex.exp_add, norm_mul, Complex.ofReal_mul]
  exact (calc (‖w‖ : ℂ) * (‖γ t‖ : ℂ) *
        (Complex.exp ((φ t : ℂ) * Complex.I) * Complex.exp ((Complex.arg w : ℂ) * Complex.I))
      = ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) *
          ((‖γ t‖ : ℂ) * Complex.exp ((φ t : ℂ) * Complex.I)) := by ring
    _ = w * γ t := by rw [Complex.norm_mul_exp_arg_mul_I, ← hφ.2 t ht]).symm

private lemma loopWind_eq_zero_of_slitPlane {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Set.Icc 0 (2 * Real.pi))) (hcl : γ (2 * Real.pi) = γ 0)
    (hsl : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ t ∈ Complex.slitPlane) :
    loopWind γ = 0 :=
  loopWind_eq_of_has ⟨fun t ht => Complex.slitPlane_ne_zero (hsl t ht), hcl,
    fun t => Complex.arg (γ t),
    ⟨fun t ht => (Complex.continuousAt_arg (hsl t ht)).comp_continuousWithinAt (hγ t ht),
      fun t _ => (Complex.norm_mul_exp_arg_mul_I (γ t)).symm⟩, by dsimp only; rw [hcl]; ring⟩

private lemma loopWind_eq_zero_of_omit_ray {γ : ℝ → ℂ} {u : ℂ} (hu : u ≠ 0)
    (hγ : ContinuousOn γ (Set.Icc 0 (2 * Real.pi))) (hcl : γ (2 * Real.pi) = γ 0)
    (homit : ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ s : ℝ, s ≤ 0 → γ t ≠ (s : ℂ) * u) :
    loopWind γ = 0 := by
  have hnz : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ t ≠ 0 := fun t ht => by
    simpa using homit t ht 0 le_rfl
  rw [← loopWind_mul_const (inv_ne_zero hu) hγ hnz hcl]
  refine loopWind_eq_zero_of_slitPlane (continuousOn_const.mul hγ) (by rw [hcl]) fun t ht => ?_
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  have hre : (u⁻¹ * γ t).re ≤ 0 := not_lt.1 fun h => hnot (Or.inl h)
  have him : (u⁻¹ * γ t).im = 0 := Classical.not_not.1 fun h => hnot (Or.inr h)
  exact homit t ht (u⁻¹ * γ t).re hre (by
    calc γ t = u * (u⁻¹ * γ t) := by rw [mul_inv_cancel_left₀ hu]
      _ = ((u⁻¹ * γ t).re : ℂ) * u := by
          conv_lhs => rw [show u⁻¹ * γ t = ((u⁻¹ * γ t).re : ℂ) from
            Complex.ext rfl (by simpa using him)]
          rw [mul_comm])

private lemma loopWind_eq_zero_of_halfplane {γ : ℝ → ℂ} {u : ℂ} (hu : u ≠ 0)
    (hγ : ContinuousOn γ (Set.Icc 0 (2 * Real.pi))) (hcl : γ (2 * Real.pi) = γ 0)
    (hhp : ∀ t ∈ Set.Icc 0 (2 * Real.pi), 0 < (γ t * starRingEnd ℂ u).re) :
    loopWind γ = 0 :=
  loopWind_eq_zero_of_omit_ray hu hγ hcl fun t ht s hs heq => by
    have hpos := hhp t ht
    rw [heq, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re] at hpos
    nlinarith [Complex.normSq_pos.2 hu]

private lemma holder_winding_support_diam {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (hz₁ : windingNumber r f z₁ ≠ 0) (hz₂ : windingNumber r f z₂ ≠ 0) :
    ‖z₁ - z₂‖ ≤ (Real.pi * r) ^ α := by
  have hfc : Continuous f := holder_continuous hr hα hf
  by_contra hgt
  set u := z₁ - z₂
  have hlt : (Real.pi * r) ^ α < ‖u‖ := not_le.1 hgt
  have hu_ne : toComplexVec u ≠ 0 := fun h => by
    have := toComplexVec_norm u; rw [h, norm_zero] at this
    linarith [show (0 : ℝ) ≤ (Real.pi * r) ^ α by positivity]
  have hex_ge : ∀ z : EuclideanSpace ℝ (Fin 2), windingNumber r f z ≠ 0 →
      ∀ w : EuclideanSpace ℝ (Fin 2), toComplexVec w ≠ 0 →
        ∃ x : circleOfRadius r, 0 ≤ @inner ℝ _ _ (f x - z) w := fun z hzw w hwn => by
    by_contra hall
    have hz_out : z ∉ Set.range f := fun h => hzw (windingNumber_of_mem_range r f h)
    refine hzw (windingNumber_eq_loopWind hr f hz_out |>.trans ?_)
    refine loopWind_eq_zero_of_halfplane (neg_ne_zero.2 hwn)
      (toComplexVec_continuous.comp ((hfc.comp (circleMk_continuous hr.le)).sub
        continuous_const)).continuousOn
      (by simp [show circleMk hr.le (2 * Real.pi) = circleMk hr.le 0 by
        simpa using circleMk_periodic hr.le 0])
      fun t _ => ?_
    have hneg : @inner ℝ _ _ (f (circleMk hr.le t) - z) w < 0 :=
      not_le.1 fun h => hall ⟨circleMk hr.le t, h⟩
    rw [euclid2_inner] at hneg
    simp only [map_neg, mul_neg, Complex.neg_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, toComplexVec]
    linarith
  obtain ⟨x₁, hx₁⟩ := hex_ge z₁ hz₁ u hu_ne
  obtain ⟨x₂, hx₂⟩ := hex_ge z₂ hz₂ (-u) (by
    rw [show toComplexVec (-u) = -toComplexVec u by apply Complex.ext <;> simp [toComplexVec]]
    exact neg_ne_zero.2 hu_ne)
  rw [inner_neg_right] at hx₂
  have hdiff : ‖u‖ ^ 2 ≤ @inner ℝ _ _ (f x₁ - f x₂) u := by
    rw [show f x₁ - f x₂ = (f x₁ - z₁) - (f x₂ - z₂) + u by simp [u]; abel,
      inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hfb : ‖f x₁ - f x₂‖ ≤ (Real.pi * r) ^ α :=
    (hf x₁ x₂).trans (Real.rpow_le_rpow (circlePathDist_nonneg hr.le x₁ x₂)
      (circlePathDist_le_pi_mul hr.le x₁ x₂) hα.le)
  have hup : 0 < ‖u‖ := by rw [← toComplexVec_norm]; exact norm_pos_iff.2 hu_ne
  nlinarith [real_inner_le_norm (f x₁ - f x₂) u, mul_le_mul_of_nonneg_right hfb hup.le]

private lemma mapsIntoCircle_lift {r : ℝ} (hr : 0 < r)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f)
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    (hsub : Set.range f ⊆ {p : EuclideanSpace ℝ (Fin 2) | ‖p - c‖ = R}) :
    ∃ (φ : ℝ → ℝ) (m : ℤ),
      Continuous φ ∧
        (∀ t : ℝ, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi * (m : ℝ)) ∧
        (∀ t : ℝ, f (circleMk hr.le t) =
          c + R • planeVec (Real.cos (φ t)) (Real.sin (φ t))) := by
  set γ : ℝ → ℂ := fun t => toComplexVec (f (circleMk hr.le t) - c)
  have hγc : Continuous γ :=
    toComplexVec_continuous.comp ((hf.comp (circleMk_continuous hr.le)).sub continuous_const)
  have hγp : Function.Periodic γ (2 * Real.pi) :=
    fun t => by simp only [γ, circleMk_periodic hr.le t]
  have hγn : ∀ t : ℝ, ‖γ t‖ = R :=
    fun t => (toComplexVec_norm _).trans (hsub ⟨circleMk hr.le t, rfl⟩)
  have hnz : ∀ t ∈ Set.Icc 0 (2 * Real.pi), γ t ≠ 0 := fun t _ h => by
    have := hγn t; rw [h, norm_zero] at this; linarith
  have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases exists_hasLoopWind hγc.continuousOn hnz (by simpa using hγp 0) with ⟨_, _, φ₀, hφ₀, he₀⟩
  set m : ℤ := loopWind γ
  set φ : ℝ → ℝ := fun t =>
    φ₀ (t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ)) +
      2 * Real.pi * (m : ℝ) * (⌊t / (2 * Real.pi)⌋ : ℝ)
  have hper : ∀ t : ℝ, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi * (m : ℝ) := fun t => by
    have hfl : ⌊(t + 2 * Real.pi) / (2 * Real.pi)⌋ = ⌊t / (2 * Real.pi)⌋ + 1 := by
      rw [add_div, div_self h2p.ne', Int.floor_add_one]
    simp only [φ, hfl]; push_cast
    rw [show t + 2 * Real.pi - 2 * Real.pi * ((⌊t / (2 * Real.pi)⌋ : ℝ) + 1) =
      t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ) by ring]; ring
  have hφ_on : ∀ t ∈ Set.Icc 0 (2 * Real.pi), φ t = φ₀ t := fun t ht => by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hfl : ⌊t / (2 * Real.pi)⌋ = 0 := Int.floor_eq_iff.2
        ⟨by simpa using div_nonneg ht.1 h2p.le, by simpa using (div_lt_one h2p).2 hlt⟩
      simp [φ, hfl]
    · simp only [φ, div_self h2p.ne', Int.floor_one, Int.cast_one, mul_one, sub_self]
      linarith
  have hshift : ∀ (k : ℤ),
      ∀ s ∈ Set.Icc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)),
      φ s = φ₀ (s - 2 * Real.pi * (k : ℝ)) + 2 * Real.pi * (m : ℝ) * (k : ℝ) := by
    have hiter : ∀ (j : ℤ) (w : ℝ),
        φ (w + 2 * Real.pi * (j : ℝ)) = φ w + 2 * Real.pi * (m : ℝ) * (j : ℝ) := fun j => by
      induction j using Int.induction_on with
      | zero => intro w; simp
      | succ n ih =>
        intro w
        have h1 := ih w; push_cast at h1 ⊢
        rw [show w + 2 * Real.pi * ((n : ℝ) + 1) =
            (w + 2 * Real.pi * (n : ℝ)) + 2 * Real.pi by
          ring, hper, h1]; ring
      | pred n ih =>
        intro w
        have h0 := ih w
        push_cast at h0 ⊢
        have h1 := hper (w + 2 * Real.pi * (-(n : ℝ) - 1))
        rw [show w + 2 * Real.pi * (-(n : ℝ) - 1) + 2 * Real.pi =
          w + 2 * Real.pi * (-(n : ℝ)) by ring, h0] at h1; linarith
    intro k s hs
    conv_lhs => rw [show s = (s - 2 * Real.pi * (k : ℝ)) + 2 * Real.pi * (k : ℝ) by ring]
    rw [hiter, hφ_on _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have hseg_c : ∀ k : ℤ, ContinuousOn φ
      (Set.Icc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))) := fun k =>
    ((hφ₀.1.comp (continuousOn_id.sub continuousOn_const) fun s hs =>
      ⟨sub_nonneg.2 hs.1, by change s - 2 * Real.pi * (k : ℝ) ≤ 2 * Real.pi; linarith [hs.2]⟩).add
        continuousOn_const).congr
        fun s hs => hshift k s hs
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => by
    set k : ℤ := ⌊t / (2 * Real.pi)⌋
    have hgl := glue_continuousOn_Icc (a := 2 * Real.pi * ((k - 1 : ℤ) : ℝ))
      (c := 2 * Real.pi * (k : ℝ)) (d := 2 * Real.pi * ((k : ℝ) + 1))
      (by push_cast; linarith) (by linarith)
      (by simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using hseg_c (k - 1)) (hseg_c k)
    obtain ⟨hu0, hu2⟩ := arcMod_bounds t
    exact hgl.continuousAt (Icc_mem_nhds (by push_cast; linarith) (by linarith))
  refine ⟨φ, m, hφc, hper, fun t => ?_⟩
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  set u : ℝ := t - 2 * Real.pi * (k : ℝ)
  obtain ⟨hu0, hu2⟩ := arcMod_bounds t
  have hγu : γ t = γ u := by
    conv_lhs => rw [show t = u + k * (2 * Real.pi) by simp [u]; ring]
    exact hγp.int_mul k u
  have he := hφ₀.2 u ⟨hu0, hu2.le⟩
  rw [← hγu, hγn t] at he
  have hφtu : φ t = φ₀ u + ((m * k : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [φ, u, k]; push_cast; ring
  refine eq_add_of_sub_eq' ?_
  rw [hφtu, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    ← ofComplexVec_toComplexVec (f (circleMk hr.le t) - c)]
  change ofComplexVec (γ t) = _
  rw [he]
  apply euclid2_ext <;>
    simp [ofComplexVec, planeVec, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma ball_fin_two_eq (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (Metric.ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul' Real.pi_pos.le, mul_comm]

private lemma closedBall_fin_two_eq (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (Metric.closedBall c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul' Real.pi_pos.le, mul_comm]

private lemma circle_lift_areas {r : ℝ} (hr : 0 < r)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} {m : ℤ} (hφ : Continuous φ)
    (hper : ∀ t : ℝ, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi * (m : ℝ))
    (hf : ∀ t : ℝ, f (circleMk hr.le t) =
      c + R • planeVec (Real.cos (φ t)) (Real.sin (φ t))) :
    enclosedArea r f = (m : ℝ) * Real.pi * R ^ 2 ∧
      unsignedEnclosedArea r f = |(m : ℝ)| * Real.pi * R ^ 2 := by
  have hnorm : ∀ x : circleOfRadius r, ‖f x - c‖ = R := fun x => by
    obtain ⟨t, rfl⟩ := circleMk_surjective hr x
    rw [hf t, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, unitVec_norm, mul_one]
  set γc : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp ((φ t : ℂ) * Complex.I)
  have hγc_eq : ∀ t : ℝ, toComplexVec (f (circleMk hr.le t) - c) = γc t := fun t => by
    rw [hf t, add_sub_cancel_left]
    apply Complex.ext <;>
      simp [γc, toComplexVec, planeVec, Complex.exp_mul_I, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
  have hγc_cl : γc (2 * Real.pi) = γc 0 := by
    have h0 := hper 0; rw [zero_add] at h0
    simp only [γc, h0]
    exact congrArg ((R : ℂ) * ·) (Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩)
  have hγc_c : Continuous γc := continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hφ).mul continuous_const))
  have hγc_wind : loopWind γc = m :=
    loopWind_eq_of_has ⟨fun _ _ => mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne')
      (Complex.exp_ne_zero _), hγc_cl, φ, ⟨hφ.continuousOn, fun _ _ => by
        rw [norm_mul, Complex.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]⟩,
      by have := hper 0; rw [zero_add] at this; linarith⟩
  have hin : ∀ z ∈ Metric.ball c R, windingNumber r f z = m := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzr : z ∉ Set.range f := fun ⟨x, hx⟩ => by have := hnorm x; rw [hx] at this; linarith
    rw [windingNumber_eq_loopWind hr f hzr, ← hγc_wind]
    set H : ℝ × ℝ → ℂ := fun p => γc p.2 - ((1 - p.1 : ℝ) : ℂ) * toComplexVec (z - c)
    have h0 : (fun t => toComplexVec (f (circleMk hr.le t) - z)) = fun t => H (0, t) := funext
      fun t => by
        rw [show f (circleMk hr.le t) - z = (f (circleMk hr.le t) - c) - (z - c) by abel,
          toComplexVec_sub, hγc_eq]; simp [H]
    have h1 : γc = fun t => H (1, t) := funext fun _ => by simp [H]
    rw [h0, h1]
    refine (loopWind_homotopy ((hγc_c.comp continuous_snd).sub
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
        continuous_const)).continuousOn (fun s hs t _ heq => ?_)
      (fun s _ => by
        change γc (2 * Real.pi) - ((1 - s : ℝ) : ℂ) * toComplexVec (z - c) =
          γc 0 - ((1 - s : ℝ) : ℂ) * toComplexVec (z - c)
        rw [hγc_cl])).symm
    have hgn : ‖γc t‖ = R := by
      simp [γc, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I]
    have hsn : ‖((1 - s : ℝ) : ℂ) * toComplexVec (z - c)‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2]), toComplexVec_norm]
      nlinarith [hs.1, hs.2, norm_nonneg (z - c)]
    have heq' : ‖γc t‖ = ‖((1 - s : ℝ) : ℂ) * toComplexVec (z - c)‖ :=
      congrArg norm (sub_eq_zero.1 heq)
    linarith
  have hout : ∀ z : EuclideanSpace ℝ (Fin 2), R < ‖z - c‖ → windingNumber r f z = 0 :=
    fun z hz => by
      have hzr : z ∉ Set.range f := fun ⟨x, hx⟩ => by have := hnorm x; rw [hx] at this; linarith
      rw [windingNumber_eq_loopWind hr f hzr]
      have hw : toComplexVec (c - z) ≠ 0 := fun h => by
        have := toComplexVec_norm (c - z); rw [h, norm_zero, norm_sub_rev] at this; linarith
      refine loopWind_eq_zero_of_halfplane hw
        ((hγc_c.add continuous_const).continuousOn.congr fun t _ => by
          change toComplexVec (f (circleMk hr.le t) - z) = γc t + toComplexVec (c - z)
          rw [show f (circleMk hr.le t) - z = (f (circleMk hr.le t) - c) + (c - z) by abel,
            toComplexVec_add, hγc_eq])
        (by
          have hp : circleMk hr.le (2 * Real.pi) = circleMk hr.le 0 := by
            simpa using circleMk_periodic hr.le 0
          change toComplexVec (f (circleMk hr.le (2 * Real.pi)) - z) = _
          rw [hp])
        fun t _ => ?_
      have h1 : 0 < @inner ℝ _ _ (f (circleMk hr.le t) - z) (c - z) := by
        rw [show f (circleMk hr.le t) - z = (f (circleMk hr.le t) - c) + (c - z) by abel,
          inner_add_left, real_inner_self_eq_norm_sq, norm_sub_rev]
        have hcs := abs_real_inner_le_norm (f (circleMk hr.le t) - c) (c - z)
        rw [hnorm, norm_sub_rev] at hcs
        nlinarith [(abs_le.1 hcs).1]
      rw [euclid2_inner] at h1
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, toComplexVec]; linarith
  have hsph : MeasureTheory.volume (Metric.sphere c R) = 0 := by
    rw [Metric.closedBall_sdiff_ball.symm,
      MeasureTheory.measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        (by rw [ball_fin_two_eq c hR.le]; exact ENNReal.ofReal_ne_top),
      closedBall_fin_two_eq c hR.le, ball_fin_two_eq c hR.le, tsub_self]
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2),
      (windingNumber r f z : ℝ) = (Metric.ball c R).indicator (fun _ => (m : ℝ)) z :=
    (ae_notMem hsph).mono fun z hz => by
      change z ∉ Metric.sphere c R at hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hm' : z ∈ Metric.ball c R := by rwa [Metric.mem_ball, dist_eq_norm]
        rw [Set.indicator_of_mem hm', hin z hm']
      · have hm' : z ∉ Metric.ball c R := by rw [Metric.mem_ball, dist_eq_norm]; linarith
        rw [Set.indicator_of_notMem hm', hout z hgt, Int.cast_zero]
  have hvb : (MeasureTheory.volume (Metric.ball c R)).toReal = Real.pi * R ^ 2 := by
    rw [ball_fin_two_eq c hR.le, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [enclosedArea, MeasureTheory.integral_congr_ae hae,
      MeasureTheory.integral_indicator measurableSet_ball, MeasureTheory.setIntegral_const,
      MeasureTheory.measureReal_def, hvb, smul_eq_mul]; ring
  · have hae_abs : (fun z => |(windingNumber r f z : ℝ)|) =ᵐ[MeasureTheory.volume]
        (Metric.ball c R).indicator (fun _ => |(m : ℝ)|) :=
      hae.mono fun z hz => by dsimp only; rw [hz]; by_cases hzb : z ∈ Metric.ball c R <;> simp [hzb]
    rw [unsignedEnclosedArea, MeasureTheory.integral_congr_ae hae_abs,
      MeasureTheory.integral_indicator measurableSet_ball, MeasureTheory.setIntegral_const,
      MeasureTheory.measureReal_def, hvb, smul_eq_mul]; ring

private lemma const_loop_areas {r : ℝ} (hr : 0 < r)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (c : EuclideanSpace ℝ (Fin 2))
    (hf : ∀ x : circleOfRadius r, f x = c) :
    enclosedArea r f = 0 ∧ unsignedEnclosedArea r f = 0 := by
  have hall : ∀ z : EuclideanSpace ℝ (Fin 2), windingNumber r f z = 0 := fun z => by
    by_cases hzc : z = c
    · subst hzc; exact windingNumber_of_mem_range r f ⟨circleMk hr.le 0, hf _⟩
    · have hzr : z ∉ Set.range f := fun ⟨x, hx⟩ => hzc (hx.symm.trans (hf x))
      rw [windingNumber_eq_loopWind hr f hzr,
        show (fun t => toComplexVec (f (circleMk hr.le t) - z)) = fun _ => toComplexVec (c - z)
          from funext fun _ => by rw [hf]]
      have hne : toComplexVec (c - z) ≠ 0 := fun h => by
        have := toComplexVec_norm (c - z); rw [h, norm_zero] at this
        exact hzc (sub_eq_zero.1 (norm_eq_zero.1 this.symm)).symm
      exact loopWind_eq_of_has ⟨fun _ _ => hne, rfl,
        fun _ => Complex.arg (toComplexVec (c - z)),
        ⟨continuousOn_const, fun _ _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩, by ring⟩
  simp [enclosedArea, unsignedEnclosedArea, hall]

private lemma prod_to_euclid2_mp : MeasureTheory.MeasurePreserving
    (fun p : ℝ × ℝ => planeVec p.1 p.2) MeasureTheory.volume MeasureTheory.volume := by
  have hmp : MeasureTheory.MeasurePreserving
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      MeasureTheory.volume MeasureTheory.volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have heq : (fun p : ℝ × ℝ => planeVec p.1 p.2) =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm :=
    funext fun _ => euclid2_ext rfl rfl
  rwa [heq]

private lemma polar_starShaped_enclosedArea {r α : ℝ} (hr : 0 < r)
    (hα₁ : 1 / 2 < α) (_hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {c : EuclideanSpace ℝ (Fin 2)} {φ₀ : ℝ} {ρ : ℝ → ℝ}
    (hρc : Continuous ρ) (hρp : Function.Periodic ρ (2 * Real.pi)) (hρn : ∀ t : ℝ, 0 ≤ ρ t)
    (hfp : ∀ t : ℝ, f (circleMk hr.le t) =
      c + ρ t • planeVec (Real.cos (t + φ₀)) (Real.sin (t + φ₀))) :
    enclosedArea r f = (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), ρ t ^ 2 := by
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z ≠ c ∧ ‖z - c‖ < ρ (Complex.arg (toComplexVec (z - c)) - φ₀)}
  have hunit : ∀ t : ℝ, toComplexVec (f (circleMk hr.le t) - c) =
      (ρ t : ℂ) * Complex.exp (((t + φ₀ : ℝ) : ℂ) * Complex.I) := fun t => by
    rw [hfp t, add_sub_cancel_left, planeVec_smul]
    have hcs : Complex.exp (((t + φ₀ : ℝ) : ℂ) * Complex.I) =
        ⟨Real.cos (t + φ₀), Real.sin (t + φ₀)⟩ := by
      set θ : ℝ := t + φ₀
      rw [Complex.exp_mul_I]
      apply Complex.ext <;>
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [hcs]
    apply Complex.ext <;> simp [toComplexVec, planeVec]
  have hexp_eq_rho : ∀ {t θ : ℝ},
      Complex.exp (((t + φ₀ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ + φ₀ : ℝ) : ℂ) * Complex.I) → ρ t = ρ θ := fun {t θ} he => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him : t + φ₀ = θ + φ₀ + (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using congrArg Complex.im hk
    rw [show t = θ + k * (2 * Real.pi) by linarith]; exact hρp.int_mul k θ
  have hwind_one : ∀ z ∈ U, windingNumber r f z = 1 := fun z ⟨hzc, hlt⟩ => by
    set w := toComplexVec (z - c)
    set θ := Complex.arg w - φ₀
    have hw_exp : w = (‖z - c‖ : ℂ) * Complex.exp (((θ + φ₀ : ℝ) : ℂ) * Complex.I) := by
      simp only [θ, sub_add_cancel, ← toComplexVec_norm]
      exact (Complex.norm_mul_exp_arg_mul_I w).symm
    have hzp : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
    have hzr : z ∉ Set.range f := by
      rintro ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ := circleMk_surjective hr x
      have hrt : ρ t = ‖f (circleMk hr.le t) - c‖ := by
        rw [hfp t, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hρn t),
          unitVec_norm, mul_one]
      have heq := (hunit t).symm.trans hw_exp
      rw [hrt] at heq
      have hρt := hexp_eq_rho (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hzp.ne') heq)
      linarith
    rw [windingNumber_eq_loopWind hr f hzr]
    set R₀ := ρ θ
    have hR₀ : 0 < R₀ := lt_of_le_of_lt hzp.le hlt
    set H : ℝ × ℝ → ℂ := fun p =>
      (((1 - p.1) * ρ p.2 + p.1 * R₀ : ℝ) : ℂ) *
        Complex.exp (((p.2 + φ₀ : ℝ) : ℂ) * Complex.I) - ((1 - p.1 : ℝ) : ℂ) * w
    have h0 : (fun t => toComplexVec (f (circleMk hr.le t) - z)) = fun t => H (0, t) :=
      funext fun t => by
        rw [show f (circleMk hr.le t) - z = (f (circleMk hr.le t) - c) - (z - c) by abel,
          toComplexVec_sub, hunit]; simp [H, w]
    have hH1 : ∀ t : ℝ, H (1, t) = (R₀ : ℂ) * Complex.exp (((t + φ₀ : ℝ) : ℂ) * Complex.I) :=
      fun t => by simp [H]
    have h1 : loopWind (fun t => H (1, t)) = 1 :=
      loopWind_eq_of_has ⟨fun t _ => by
        dsimp only; rw [hH1 t]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR₀.ne') (Complex.exp_ne_zero _),
        by
          dsimp only; rw [hH1, hH1]
          exact congrArg ((R₀ : ℂ) * ·)
            (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩),
        fun t => t + φ₀, ⟨(continuous_id.add continuous_const).continuousOn, fun t _ => by
          dsimp only; rw [hH1 t, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]⟩, by dsimp only; push_cast; ring⟩
    rw [h0, ← h1]
    refine (loopWind_homotopy ?_ ?_ ?_).symm
    · have hc1 : Continuous (fun p : ℝ × ℝ => (1 - p.1) * ρ p.2 + p.1 * R₀) :=
        ((continuous_const.sub continuous_fst).mul (hρc.comp continuous_snd)).add
          (continuous_fst.mul continuous_const)
      exact (((Complex.continuous_ofReal.comp hc1).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_snd.add continuous_const)).mul
          continuous_const))).sub
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
          continuous_const)).continuousOn
    · intro s hs t _ heq
      set A := (1 - s) * ρ t + s * R₀
      set B := (1 - s) * ‖z - c‖
      have hab : (A : ℂ) * Complex.exp (((t + φ₀ : ℝ) : ℂ) * Complex.I) =
          (B : ℂ) * Complex.exp (((θ + φ₀ : ℝ) : ℂ) * Complex.I) := by
        simpa [H, A, B, hw_exp, mul_assoc] using sub_eq_zero.1 heq
      have hAn : 0 ≤ A := add_nonneg (mul_nonneg (by linarith [hs.2]) (hρn t))
        (mul_nonneg hs.1 hR₀.le)
      have hBn : 0 ≤ B := mul_nonneg (by linarith [hs.2]) hzp.le
      have hAB : A = B := by
        have hnh := congrArg norm hab
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hAn,
          Real.norm_of_nonneg hBn, Complex.norm_exp_ofReal_mul_I, mul_one] at hnh
        exact hnh
      by_cases hs1 : s = 1
      · simp [A, B, hs1] at hAB; linarith
      · have h1s : 0 < 1 - s := by linarith [lt_of_le_of_ne hs.2 hs1]
        have hBp : 0 < B := mul_pos h1s hzp
        rw [hAB] at hab
        have hρt : ρ t = R₀ := hexp_eq_rho (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hBp.ne') hab)
        have hAv : A = R₀ := by simp only [A, hρt]; ring
        have hBl : B < R₀ := by nlinarith [hs.1]
        linarith
    · intro s _
      have he : Complex.exp (((2 * Real.pi + φ₀ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((0 + φ₀ : ℝ) : ℂ) * Complex.I) :=
        Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩
      simp only [H, show ρ (2 * Real.pi) = ρ 0 by simpa using hρp 0, he]
  have hwind_zero : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ c →
      ρ (Complex.arg (toComplexVec (z - c)) - φ₀) < ‖z - c‖ →
      windingNumber r f z = 0 := fun z hzc hgt => by
    set w := toComplexVec (z - c)
    have hzp : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
    have hw : w ≠ 0 := fun h => by
      have := toComplexVec_norm (z - c); change ‖w‖ = ‖z - c‖ at this
      rw [h, norm_zero] at this; linarith
    set θ := Complex.arg w - φ₀
    have hw_exp : w = (‖z - c‖ : ℂ) * Complex.exp (((θ + φ₀ : ℝ) : ℂ) * Complex.I) := by
      simp only [θ, sub_add_cancel, ← toComplexVec_norm]
      exact (Complex.norm_mul_exp_arg_mul_I w).symm
    have homit : ∀ (t s : ℝ), s ≤ 0 →
        toComplexVec (f (circleMk hr.le t) - z) ≠ (s : ℂ) * (-w) := fun t s hs heq => by
      have h1 : toComplexVec (f (circleMk hr.le t) - c) = ((1 - s : ℝ) : ℂ) * w := by
        rw [show f (circleMk hr.le t) - z = (f (circleMk hr.le t) - c) - (z - c) by abel,
          toComplexVec_sub] at heq
        rw [eq_add_of_sub_eq' heq]; push_cast; ring
      rw [hunit t, hw_exp, ← mul_assoc, ← Complex.ofReal_mul] at h1
      have hrp : 0 < (1 - s) * ‖z - c‖ := mul_pos (by linarith) hzp
      have hne : ρ t = (1 - s) * ‖z - c‖ := by
        have hn1 := congrArg norm h1
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρn t),
          Real.norm_of_nonneg hrp.le, Complex.norm_exp_ofReal_mul_I, mul_one] at hn1
        exact hn1
      rw [hne] at h1
      have hρt := hexp_eq_rho (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hrp.ne') h1)
      nlinarith
    have hzr : z ∉ Set.range f := by
      rintro ⟨x, rfl⟩; obtain ⟨t, rfl⟩ := circleMk_surjective hr x
      exact homit t 0 le_rfl
        (by rw [sub_self, Complex.ofReal_zero, zero_mul]; exact Complex.ext rfl rfl)
    rw [windingNumber_eq_loopWind hr f hzr]
    exact loopWind_eq_zero_of_omit_ray (neg_ne_zero.2 hw)
      (toComplexVec_continuous.comp (((holder_continuous hr (by linarith) hf).comp
        (circleMk_continuous hr.le)).sub continuous_const)).continuousOn
      (by simp [show circleMk hr.le (2 * Real.pi) = circleMk hr.le 0 by
        simpa using circleMk_periodic hr.le 0])
      fun t _ s hs => homit t s hs
  have hbd_sub : {z : EuclideanSpace ℝ (Fin 2) |
      z = c ∨ ‖z - c‖ = ρ (Complex.arg (toComplexVec (z - c)) - φ₀)} ⊆
      {c} ∪ Set.range f := fun z hz => by
    rcases hz with rfl | heq
    · exact Or.inl rfl
    · by_cases hzc : z = c
      · exact Or.inl hzc
      · refine Or.inr ⟨circleMk hr.le (Complex.arg (toComplexVec (z - c)) - φ₀), ?_⟩
        rw [hfp _, ← heq, sub_add_cancel]
        have h1 := Complex.norm_mul_cos_arg (toComplexVec (z - c))
        have h2 := Complex.norm_mul_sin_arg (toComplexVec (z - c))
        rw [toComplexVec_norm] at h1 h2
        rw [show ‖z - c‖ • planeVec (Real.cos (Complex.arg (toComplexVec (z - c))))
          (Real.sin (Complex.arg (toComplexVec (z - c)))) = z - c from euclid2_ext h1 h2,
          add_sub_cancel]
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2),
      (windingNumber r f z : ℝ) = U.indicator (fun _ => (1 : ℝ)) z :=
    (ae_notMem (MeasureTheory.measure_mono_null hbd_sub
      (MeasureTheory.measure_union_null (MeasureTheory.measure_singleton c)
        (holder_range_volume_zero hr hα₁ hf)))).mono fun z hz => by
      have hzc : z ≠ c := fun h => hz (Or.inl h)
      rcases lt_or_gt_of_ne (show ‖z - c‖ ≠ _ from fun h => hz (Or.inr h)) with hlt | hgt
      · have hm : z ∈ U := ⟨hzc, hlt⟩; simp [Set.indicator_of_mem hm, hwind_one z hm]
      · have hm : z ∉ U := fun h => (not_lt.2 hgt.le) h.2
        simp [Set.indicator_of_notMem hm, hwind_zero z hzc hgt]
  have hequiv : MeasureTheory.MeasurePreserving
      (fun p : ℝ × ℝ => c + planeVec p.1 p.2) MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_add_left MeasureTheory.volume c).comp prod_to_euclid2_mp
  have hU_meas : MeasurableSet U := by
    have harg_m : Measurable (fun z : EuclideanSpace ℝ (Fin 2) =>
        Complex.arg (toComplexVec (z - c))) :=
      Complex.measurable_arg.comp (toComplexVec_continuous.comp
        (continuous_id.sub continuous_const)).measurable
    exact (measurableSet_singleton c).compl.inter
      (measurableSet_lt (continuous_id.sub continuous_const).norm.measurable
        (hρc.measurable.comp (harg_m.sub measurable_const)))
  set V : Set (ℝ × ℝ) := {p | p ≠ (0, 0) ∧
    Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < ρ (Complex.arg ⟨p.1, p.2⟩ - φ₀)}
  have hpre : (fun p : ℝ × ℝ => c + planeVec p.1 p.2) ⁻¹' U = V := by
    ext ⟨x, y⟩
    have hn : ‖planeVec x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), planeVec_norm_sq]
    have hne : c + planeVec x y ≠ c ↔ (x, y) ≠ (0, 0) := by
      simp only [ne_eq, add_eq_left, Prod.mk.injEq]
      exact ⟨fun h ⟨hx, hy⟩ => h (by rw [hx, hy]; exact planeVec_zero),
        fun h hp => h ⟨congrArg (fun v => v.ofLp 0) hp, congrArg (fun v => v.ofLp 1) hp⟩⟩
    change (c + planeVec x y ≠ c ∧
      ‖c + planeVec x y - c‖ < ρ (Complex.arg (toComplexVec (c + planeVec x y - c)) - φ₀)) ↔ _
    rw [add_sub_cancel_left, hne, hn]; rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρc.continuousOn : ContinuousOn ρ (Set.Icc 0 (2 * Real.pi)))
  set B : ℝ := max M 0
  have hB : 0 ≤ B := le_max_right M 0
  have hρ_le : ∀ t : ℝ, ρ t ≤ B := fun t => by
    set u := t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ)
    rw [show ρ t = ρ u by
      conv_lhs => rw [show t = u + ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) by simp [u]; ring]
      exact hρp.int_mul _ u]
    obtain ⟨h1, h2⟩ := arcMod_bounds t
    exact (le_abs_self _).trans ((hM u ⟨h1, h2.le⟩).trans (le_max_left M 0))
  have hVm : MeasurableSet V := hpre ▸ hU_meas.preimage hequiv.measurable
  rw [enclosedArea, MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_indicator hU_meas, MeasureTheory.setIntegral_const, smul_eq_mul,
    mul_one, MeasureTheory.measureReal_def, ← hequiv.measure_preimage hU_meas.nullMeasurableSet,
    hpre]
  have hlhs : (MeasureTheory.volume V).toReal =
      ∫ p : ℝ × ℝ, V.indicator (fun _ => (1 : ℝ)) p := by
    rw [MeasureTheory.integral_indicator hVm, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one, MeasureTheory.measureReal_def]
  rw [hlhs, ← integral_comp_polarCoord_symm (V.indicator (fun _ => (1 : ℝ)))]
  have hpt : ∀ q ∈ polarCoord.target,
      q.1 • V.indicator (fun _ => (1 : ℝ)) (polarCoord.symm q) =
        if q.1 < ρ (q.2 - φ₀) then q.1 else 0 := by
    rintro ⟨s, θ⟩ hq
    simp only [polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hq
    rcases hq with ⟨hs, hθ1, hθ2⟩
    have hsq : Real.sqrt ((s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2) = s := by
      rw [show (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 by
        linear_combination s ^ 2 * Real.cos_sq_add_sin_sq θ, Real.sqrt_sq hs.le]
    have hne : (s * Real.cos θ, s * Real.sin θ) ≠ (0, 0) := fun h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      have hzero : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = 0 := by rw [h1, h2]; ring
      have hs2 : s ^ 2 = 0 := by linear_combination hzero - s ^ 2 * Real.cos_sq_add_sin_sq θ
      nlinarith
    have harg : Complex.arg ⟨s * Real.cos θ, s * Real.sin θ⟩ = θ := by
      have hc : (⟨s * Real.cos θ, s * Real.sin θ⟩ : ℂ) =
          (s : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      rw [hc, Complex.arg_real_mul _ hs, Complex.arg_cos_add_sin_mul_I ⟨hθ1, hθ2.le⟩]
    have hmem : polarCoord.symm (s, θ) ∈ V ↔ s < ρ (θ - φ₀) := by
      change ((s * Real.cos θ, s * Real.sin θ) ≠ (0, 0) ∧
        Real.sqrt ((s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2) <
          ρ (Complex.arg ⟨s * Real.cos θ, s * Real.sin θ⟩ - φ₀)) ↔ _
      rw [hsq, harg]
      exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
    simp only [smul_eq_mul]
    by_cases hlt : s < ρ (θ - φ₀)
    · rw [Set.indicator_of_mem (hmem.2 hlt), if_pos hlt, mul_one]
    · rw [Set.indicator_of_notMem (mt hmem.1 hlt), if_neg hlt, mul_zero]
  have hint_fn : MeasureTheory.IntegrableOn
      (fun q : ℝ × ℝ => if q.1 < ρ (q.2 - φ₀) then q.1 else 0)
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) MeasureTheory.volume := by
    have hmeas : Measurable (fun q : ℝ × ℝ => if q.1 < ρ (q.2 - φ₀) then q.1 else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst
        (hρc.measurable.comp (measurable_snd.sub measurable_const)))
        measurable_fst measurable_const
    have hbox : MeasureTheory.volume (Set.Ioo (0 : ℝ) B ×ˢ Set.Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hon : MeasureTheory.IntegrableOn
        (fun q : ℝ × ℝ => if q.1 < ρ (q.2 - φ₀) then q.1 else 0)
        (Set.Ioo 0 B ×ˢ Set.Ioo (-Real.pi) Real.pi) MeasureTheory.volume :=
      (MeasureTheory.integrableOn_const hbox.ne (C := B)).mono' hmeas.aestronglyMeasurable
        (MeasureTheory.ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
          fun q hq => by
            split_ifs
            · rw [Real.norm_eq_abs, abs_of_pos hq.1.1]; exact hq.1.2.le
            · simp [hB])
    rw [← MeasureTheory.integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioo)]
    have hind_eq : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ => if q.1 < ρ (q.2 - φ₀) then q.1 else 0) =
        (Set.Ioo (0 : ℝ) B ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ => if q.1 < ρ (q.2 - φ₀) then q.1 else 0) := by
      funext ⟨s, θ⟩
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · by_cases hs : 0 < s
        · by_cases hsB : s < B
          · simp [Set.indicator_of_mem, hs, hsB, hθ]
          · have hnl : ¬ s < ρ (θ - φ₀) := fun h => hsB (lt_of_lt_of_le h (hρ_le _))
            have hm1 : (s, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hs, hθ⟩
            have hm2 : (s, θ) ∉ Set.Ioo (0 : ℝ) B ×ˢ Set.Ioo (-Real.pi) Real.pi :=
              fun h => hsB h.1.2
            simp [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, hnl]
        · have hm1 : (s, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hs h.1
          have hm2 : (s, θ) ∉ Set.Ioo (0 : ℝ) B ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hs h.1.1
          simp [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      · have hm1 : (s, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        have hm2 : (s, θ) ∉ Set.Ioo (0 : ℝ) B ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        simp [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hind_eq, MeasureTheory.integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact hon
  rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet hpt,
    polarCoord_target, MeasureTheory.Measure.volume_eq_prod,
    ← MeasureTheory.setIntegral_prod_swap]
  rw [MeasureTheory.setIntegral_prod (fun z : ℝ × ℝ =>
    if z.swap.1 < ρ (z.swap.2 - φ₀) then z.swap.1 else 0) hint_fn.swap]
  have hinner : ∀ θ : ℝ,
      ∫ s in Set.Ioi (0 : ℝ), (if s < ρ (θ - φ₀) then s else 0) =
        (1 / 2) * ρ (θ - φ₀) ^ 2 := fun θ => by
    have heq : Set.EqOn (fun s : ℝ => if s < ρ (θ - φ₀) then s else 0)
        ((Set.Ioo 0 (ρ (θ - φ₀))).indicator id) (Set.Ioi 0) := fun s hs => by
      dsimp only
      by_cases hlt : s < ρ (θ - φ₀)
      · have hmem' : s ∈ Set.Ioo 0 (ρ (θ - φ₀)) := ⟨hs, hlt⟩
        rw [if_pos hlt, Set.indicator_of_mem hmem', id]
      · have hnm : s ∉ Set.Ioo 0 (ρ (θ - φ₀)) := fun h => hlt h.2
        rw [if_neg hlt, Set.indicator_of_notMem hnm]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo, max_self,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hρn (θ - φ₀))]
    change (∫ x in (0 : ℝ)..ρ (θ - φ₀), x) = (1 / 2) * ρ (θ - φ₀) ^ 2
    rw [integral_id]; ring
  simp_rw [Prod.swap_prod_mk]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ => hinner θ,
    MeasureTheory.integral_const_mul]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hp2 : Function.Periodic (fun θ : ℝ => ρ (θ - φ₀) ^ 2) (2 * Real.pi) := fun θ => by
    dsimp only
    rw [show θ + 2 * Real.pi - φ₀ = (θ - φ₀) + 2 * Real.pi by ring, hρp (θ - φ₀)]
  have h1 := hp2.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h1
  rw [h1, intervalIntegral.integral_comp_sub_right (fun t => ρ t ^ 2) φ₀]
  have hp3 : Function.Periodic (fun t : ℝ => ρ t ^ 2) (2 * Real.pi) := fun t => by
    dsimp only; rw [hρp t]
  have h2 := hp3.intervalIntegral_add_eq (-φ₀) 0
  simpa [sub_eq_add_neg, add_comm] using h2

/-! ### Exact polygonal winding decomposition and triangle/shoelace area -/

private noncomputable def polyLoop (N : ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  let s : ℝ := t * (N : ℝ) / (2 * Real.pi)
  let j : ℕ := ⌊s⌋₊
  let u : ℝ := s - (j : ℝ)
  ((1 - u : ℝ) : ℂ) * v j + (u : ℂ) * v (j + 1)

private def segSet (a b : ℂ) : Set ℂ :=
  {z | ∃ u ∈ Set.Icc (0 : ℝ) 1, z = ((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b}

private lemma div_mem_slitPlane_of_notMem_seg {a b z : ℂ} (hz : z ∉ segSet a b) :
    (b - z) / (a - z) ∈ Complex.slitPlane := by
  have ha : a - z ≠ 0 := fun h => hz ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub_eq_zero.1 h]⟩
  have hb : b - z ≠ 0 := fun h => hz ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [sub_eq_zero.1 h]⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  have hre : ((b - z) / (a - z)).re ≤ 0 := not_lt.1 fun h => hnot (Or.inl h)
  have him : ((b - z) / (a - z)).im = 0 := Classical.not_not.1 fun h => hnot (Or.inr h)
  set q : ℝ := ((b - z) / (a - z)).re
  have hq_eq : (b - z) / (a - z) = (q : ℂ) := Complex.ext rfl him
  have hq_neg : q < 0 := lt_of_le_of_ne hre fun h0 => by
    rw [h0, Complex.ofReal_zero] at hq_eq; exact div_ne_zero hb ha hq_eq
  have hb_eq : b = z + (q : ℂ) * (a - z) := eq_add_of_sub_eq' ((div_eq_iff ha).1 hq_eq)
  have h1q : 0 < 1 - q := by linarith
  have h1qc : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1q.ne'
  refine hz ⟨1 / (1 - q), ⟨by positivity, (div_le_one h1q).2 (by linarith)⟩, ?_⟩
  rw [hb_eq]
  apply mul_left_cancel₀ h1qc
  have hc1 : ((1 - q : ℝ) : ℂ) * ((1 - 1 / (1 - q) : ℝ) : ℂ) = ((-q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; field_simp; ring
  have hc2 : ((1 - q : ℝ) : ℂ) * ((1 / (1 - q) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, mul_inv_cancel₀ h1q.ne', Complex.ofReal_one]
  calc ((1 - q : ℝ) : ℂ) * z = ((1 - q : ℝ) : ℂ) * z := rfl
    _ = (((1 - q : ℝ) : ℂ) * ((1 - 1 / (1 - q) : ℝ) : ℂ)) * a +
          (((1 - q : ℝ) : ℂ) * ((1 / (1 - q) : ℝ) : ℂ)) * (z + (q : ℂ) * (a - z)) := by
          rw [hc1, hc2]; push_cast; ring
    _ = ((1 - q : ℝ) : ℂ) * (((1 - 1 / (1 - q) : ℝ) : ℂ) * a +
          ((1 / (1 - q) : ℝ) : ℂ) * (z + (q : ℂ) * (a - z))) := by ring

private lemma seg_arg_neg {a b z : ℂ} (hz : z ∉ segSet a b) :
    Complex.arg ((a - z) / (b - z)) = -Complex.arg ((b - z) / (a - z)) := by
  have hsl := div_mem_slitPlane_of_notMem_seg hz
  rw [show (a - z) / (b - z) = ((b - z) / (a - z))⁻¹ from (inv_div _ _).symm,
    Complex.arg_inv, if_neg (Complex.slitPlane_arg_ne_pi hsl)]

private lemma polyLoop_continuousOn {N : ℕ} (hN : 0 < N) (v : ℕ → ℂ) :
    ContinuousOn (polyLoop N v) (Set.Icc 0 (2 * Real.pi)) := by
  have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  set lin : ℕ → ℝ → ℂ := fun j t =>
    let s := t * (N : ℝ) / (2 * Real.pi)
    ((1 - (s - (j : ℝ)) : ℝ) : ℂ) * v j + ((s - (j : ℝ) : ℝ) : ℂ) * v (j + 1)
  have hlin_c : ∀ j : ℕ, Continuous (lin j) := fun j => by
    have hs : Continuous (fun t : ℝ => t * (N : ℝ) / (2 * Real.pi) - (j : ℝ)) :=
      ((continuous_id.mul continuous_const).div_const _).sub continuous_const
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub hs)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp hs).mul continuous_const)
  have hag : ∀ j : ℕ, ∀ t ∈ Set.Icc (2 * Real.pi * (j : ℝ) / (N : ℝ))
      (2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (N : ℝ)), polyLoop N v t = lin j t := fun j t ht => by
    set s := t * (N : ℝ) / (2 * Real.pi)
    have hs1 : (j : ℝ) ≤ s := (le_div_iff₀ h2p).2 (by linarith [(div_le_iff₀ hNr).1 ht.1])
    have hs2 : s ≤ ((j + 1 : ℕ) : ℝ) := (div_le_iff₀ h2p).2 (by linarith [(le_div_iff₀ hNr).1 ht.2])
    rcases lt_or_eq_of_le hs2 with hlt | heq
    · have hfl : ⌊s⌋₊ = j := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hs1)).2
        ⟨hs1, by exact_mod_cast hlt⟩
      dsimp only [polyLoop, lin]
      simp only [show t * (N : ℝ) / (2 * Real.pi) = s from rfl, hfl]
    · have hfl : ⌊s⌋₊ = j + 1 := by rw [heq, Nat.floor_natCast]
      dsimp only [polyLoop, lin]
      simp only [show t * (N : ℝ) / (2 * Real.pi) = s from rfl, hfl]
      rw [heq]; push_cast; ring
  have hcov : ∀ k : ℕ, k ≤ N →
      ContinuousOn (polyLoop N v) (Set.Icc 0 (2 * Real.pi * (k : ℝ) / (N : ℝ))) := by
    intro k
    induction k with
    | zero => intro _; simp [continuousOn_singleton]
    | succ k ih =>
      intro hk
      set c := 2 * Real.pi * (k : ℝ) / (N : ℝ)
      set d := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := (hlin_c k).continuousOn.congr (hag k)
      have h0c : 0 ≤ c := by positivity
      have hcd : c ≤ d := div_le_div_of_nonneg_right (by push_cast; linarith) hNr.le
      intro t ht
      rcases lt_trichotomy t c with hlt | rfl | hgt
      · exact (h1 t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
          ⟨Set.Iio c, isOpen_Iio, hlt, fun w hw => ⟨hw.2.1, hw.1.le⟩⟩)
      · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        rcases Metric.tendsto_nhdsWithin_nhds.1 (h1 c ⟨h0c, le_rfl⟩) ε hε with ⟨δ₁, hδ₁, h₁⟩
        rcases Metric.tendsto_nhdsWithin_nhds.1 (h2 c ⟨le_rfl, hcd⟩) ε hε with ⟨δ₂, hδ₂, h₂⟩
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw hwd => ?_⟩
        by_cases hwc : w ≤ c
        · exact h₁ ⟨hw.1, hwc⟩ (lt_of_lt_of_le hwd (min_le_left _ _))
        · exact h₂ ⟨(not_le.1 hwc).le, hw.2⟩ (lt_of_lt_of_le hwd (min_le_right _ _))
      · exact (h2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
          ⟨Set.Ioi c, isOpen_Ioi, hgt, fun w hw => ⟨hw.1.le, hw.2.2⟩⟩)
  simpa [mul_div_cancel_right₀ _ hNr.ne'] using hcov N le_rfl

private lemma polyLoop_wind_sum {N : ℕ} (hN : 0 < N) {v : ℕ → ℂ} (hv : v N = v 0)
    {z : ℂ} (hz : ∀ j < N, z ∉ segSet (v j) (v (j + 1))) :
    2 * Real.pi * (loopWind (fun t => polyLoop N v t - z) : ℝ) =
      ∑ j ∈ Finset.range N, Complex.arg ((v (j + 1) - z) / (v j - z)) := by
  have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  set A : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, Complex.arg ((v (j + 1) - z) / (v j - z))
  set seg : ℕ → ℝ → ℝ := fun j t =>
    let u := t * (N : ℝ) / (2 * Real.pi) - (j : ℝ)
    Complex.arg (v 0 - z) + A j +
      Complex.arg (((((1 - u : ℝ) : ℂ) * v j + (u : ℂ) * v (j + 1)) - z) / (v j - z))
  set φ : ℝ → ℝ := fun t => seg (min ⌊t * (N : ℝ) / (2 * Real.pi)⌋₊ (N - 1)) t
  have hsl_u : ∀ j < N, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (((((1 - u : ℝ) : ℂ) * v j + (u : ℂ) * v (j + 1)) - z) / (v j - z)) ∈
        Complex.slitPlane := fun j hj u hu =>
    div_mem_slitPlane_of_notMem_seg fun ⟨w, hw, hzw⟩ =>
      hz j hj ⟨w * u, ⟨mul_nonneg hw.1 hu.1, mul_le_one₀ hw.2 hu.1 hu.2⟩, by
        rw [hzw]; push_cast; ring⟩
  have hseg_c : ∀ j < N, ContinuousOn (seg j)
      (Set.Icc (2 * Real.pi * (j : ℝ) / (N : ℝ)) (2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (N : ℝ))) :=
    fun j hj => continuousOn_const.add fun t ht => by
      have hs1 : (j : ℝ) ≤ t * (N : ℝ) / (2 * Real.pi) :=
        (le_div_iff₀ h2p).2 (by linarith [(div_le_iff₀ hNr).1 ht.1])
      have hs2 : t * (N : ℝ) / (2 * Real.pi) ≤ (j : ℝ) + 1 :=
        (div_le_iff₀ h2p).2 (by have := (le_div_iff₀ hNr).1 ht.2; push_cast at this; linarith)
      have huw : Continuous (fun w : ℝ => w * (N : ℝ) / (2 * Real.pi) - (j : ℝ)) :=
        ((continuous_id.mul continuous_const).div_const _).sub continuous_const
      have hc : Continuous (fun w : ℝ =>
          let uw := w * (N : ℝ) / (2 * Real.pi) - (j : ℝ)
          (((((1 - uw : ℝ) : ℂ) * v j + (uw : ℂ) * v (j + 1)) - z) / (v j - z))) :=
        ((((Complex.continuous_ofReal.comp (continuous_const.sub huw)).mul continuous_const).add
          ((Complex.continuous_ofReal.comp huw).mul continuous_const)).sub
          continuous_const).div_const _
      have hu0 : 0 ≤ t * (N : ℝ) / (2 * Real.pi) - (j : ℝ) :=
        sub_nonneg.2 ((le_div_iff₀ h2p).2 (by linarith [(div_le_iff₀ hNr).1 ht.1]))
      have hu1 : t * (N : ℝ) / (2 * Real.pi) - (j : ℝ) ≤ 1 := by
        have : t * (N : ℝ) / (2 * Real.pi) ≤ ((j + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ h2p).2 (by linarith [(le_div_iff₀ hNr).1 ht.2])
        push_cast at this; linarith
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (Complex.continuousAt_arg (hsl_u j hj _ ⟨hu0, hu1⟩)) hc.continuousWithinAt
  have hv_ne : ∀ j < N, v j - z ≠ 0 := fun j hj h =>
    hz j hj ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub_eq_zero.1 h]⟩
  have hφ_ag : ∀ j < N, ∀ t ∈
      Set.Icc (2 * Real.pi * (j : ℝ) / (N : ℝ)) (2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (N : ℝ)),
      φ t = seg j t := fun j hj t ht => by
    set s := t * (N : ℝ) / (2 * Real.pi)
    have hs1 : (j : ℝ) ≤ s := (le_div_iff₀ h2p).2 (by linarith [(div_le_iff₀ hNr).1 ht.1])
    have hs2 : s ≤ ((j + 1 : ℕ) : ℝ) := (div_le_iff₀ h2p).2 (by linarith [(le_div_iff₀ hNr).1 ht.2])
    rcases lt_or_eq_of_le hs2 with hlt | heq
    · have hfl : ⌊s⌋₊ = j := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hs1)).2
        ⟨hs1, by exact_mod_cast hlt⟩
      dsimp only [φ, seg]
      simp only [show t * (N : ℝ) / (2 * Real.pi) = s from rfl, hfl,
        Nat.min_eq_left (Nat.le_sub_one_of_lt hj)]
    · have hfl : ⌊s⌋₊ = j + 1 := by rw [heq, Nat.floor_natCast]
      by_cases hj1 : j + 1 < N
      · dsimp only [φ, seg]
        simp only [show t * (N : ℝ) / (2 * Real.pi) = s from rfl, hfl,
          Nat.min_eq_left (Nat.le_sub_one_of_lt hj1)]
        rw [heq, sub_self, show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring]
        simp [A, Finset.sum_range_succ, div_self (hv_ne (j + 1) hj1), add_assoc]
      · have hje : j = N - 1 := by omega
        subst hje
        dsimp only [φ, seg]
        simp only [show t * (N : ℝ) / (2 * Real.pi) = s from rfl, hfl,
          Nat.min_eq_right (Nat.le_succ _)]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)) := by
    have hcov : ∀ k : ℕ, k ≤ N →
        ContinuousOn φ (Set.Icc 0 (2 * Real.pi * (k : ℝ) / (N : ℝ))) := by
      intro k
      induction k with
      | zero => intro _; simp [continuousOn_singleton]
      | succ k ih =>
        intro hk
        exact glue_continuousOn_Icc (by positivity)
          (div_le_div_of_nonneg_right (by push_cast; linarith) hNr.le)
          (ih (Nat.le_of_succ_le hk))
          ((hseg_c k (Nat.lt_of_succ_le hk)).congr (hφ_ag k (Nat.lt_of_succ_le hk)))
    simpa [mul_div_cancel_right₀ _ hNr.ne'] using hcov N le_rfl
  have hlift_v : ∀ k : ℕ, k ≤ N →
      v k - z = (‖v k - z‖ : ℂ) *
        Complex.exp (((Complex.arg (v 0 - z) + A k : ℝ) : ℂ) * Complex.I) := by
    intro k
    induction k with
    | zero => intro _; simp [A, Complex.norm_mul_exp_arg_mul_I]
    | succ k ih =>
      intro hk
      have hklt : k < N := Nat.lt_of_succ_le hk
      have hv1 : v (k + 1) - z ≠ 0 := fun h =>
        hz k hklt ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [sub_eq_zero.1 h]⟩
      simpa [A, Finset.sum_range_succ, add_assoc] using
        complex_step_exp (hv_ne k hklt) hv1 (ih (Nat.le_of_succ_le hk))
  have hφ1 : φ (2 * Real.pi) = Complex.arg (v 0 - z) + A N := by
    have hNm : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rw [hφ_ag (N - 1) (Nat.sub_lt hN Nat.one_pos) (2 * Real.pi)
      ⟨(div_le_iff₀ hNr).2 (by
        have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.sub_le N 1); nlinarith),
        by rw [hNm, mul_div_cancel_right₀ _ hNr.ne']⟩]
    simp only [seg, mul_div_cancel_left₀ _ h2p.ne']
    have hsub : (N : ℝ) - ((N - 1 : ℕ) : ℝ) = 1 := by
      have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNm
      linarith
    rw [hsub, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul, hNm]
    have hAN : A N = A (N - 1) + Complex.arg ((v N - z) / (v (N - 1) - z)) := by
      simpa only [A, hNm] using Finset.sum_range_succ
        (fun j => Complex.arg ((v (j + 1) - z) / (v j - z))) (N - 1)
    rw [hAN]; ring
  have hφ0 : φ 0 = Complex.arg (v 0 - z) := by
    simp [φ, seg, A, div_self (hv_ne 0 hN), Complex.arg_one]
  have hnz : ∀ t ∈ Set.Icc 0 (2 * Real.pi), polyLoop N v t - z ≠ 0 := fun t ht h => by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · set s := t * (N : ℝ) / (2 * Real.pi)
      have hs0 : 0 ≤ s := div_nonneg (mul_nonneg ht.1 hNr.le) h2p.le
      have hj : ⌊s⌋₊ < N := (Nat.floor_lt hs0).2 ((div_lt_iff₀ h2p).2 (by nlinarith))
      exact hz ⌊s⌋₊ hj ⟨s - (⌊s⌋₊ : ℝ),
        ⟨sub_nonneg.2 (Nat.floor_le hs0), by linarith [Nat.lt_floor_add_one s]⟩,
        (sub_eq_zero.1 h).symm⟩
    · have hpe : polyLoop N v (2 * Real.pi) = v 0 := by
        simp [polyLoop, mul_div_cancel_left₀ _ h2p.ne', hv]
      rw [hpe] at h
      exact hv_ne 0 hN h
  have hlift : IsComplexLift 0 (2 * Real.pi) (fun t => polyLoop N v t - z) φ := by
    refine ⟨hφ_cont, fun t ht => ?_⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · set s := t * (N : ℝ) / (2 * Real.pi)
      have hs0 : 0 ≤ s := div_nonneg (mul_nonneg ht.1 hNr.le) h2p.le
      set j := ⌊s⌋₊
      have hj : j < N := (Nat.floor_lt hs0).2 ((div_lt_iff₀ h2p).2 (by nlinarith))
      have hj2 : s < ((j + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one s
      rw [hφ_ag j hj t ⟨(div_le_iff₀ hNr).2 (by linarith [(le_div_iff₀ h2p).1 (Nat.floor_le hs0)]),
        (le_div_iff₀ hNr).2 (by linarith [(div_lt_iff₀ h2p).1 hj2])⟩]
      have hst := complex_step_exp (hv_ne j hj) (hnz t ht) (hlift_v j hj.le)
      dsimp only [seg, polyLoop] at hst ⊢
      simpa only [show t * (N : ℝ) / (2 * Real.pi) = s from rfl, add_assoc] using hst
    · dsimp only
      rw [show polyLoop N v (2 * Real.pi) = v N by
        simp [polyLoop, mul_div_cancel_left₀ _ h2p.ne'], hφ1]
      exact hlift_v N le_rfl
  have hcl : polyLoop N v (2 * Real.pi) - z = polyLoop N v 0 - z := by
    simp [polyLoop, mul_div_cancel_left₀ _ h2p.ne', hv]
  have hk : HasLoopWind (fun t => polyLoop N v t - z)
      (loopWind (fun t => polyLoop N v t - z)) :=
    exists_hasLoopWind ((polyLoop_continuousOn hN v).sub continuousOn_const) hnz hcl
  obtain ⟨_, _, ψ, hψ, heψ⟩ := hk
  obtain ⟨m, hm⟩ := complexLift_diff_const h2p.le hnz hlift hψ
  have h0m := hm 0 ⟨le_rfl, h2p.le⟩
  have h1m := hm (2 * Real.pi) ⟨h2p.le, le_rfl⟩
  calc 2 * Real.pi * (loopWind (fun t => polyLoop N v t - z) : ℝ)
      = ψ (2 * Real.pi) - ψ 0 := heψ.symm
    _ = φ (2 * Real.pi) - φ 0 := by linarith
    _ = A N := by rw [hφ1, hφ0]; ring

private noncomputable def triWind (a b c : ℂ) (z : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  let w := toComplexVec z
  let f : ℕ → ℂ := fun j => if j % 3 = 0 then a else if j % 3 = 1 then b else c
  @dite ℤ (w ∉ segSet a b ∧ w ∉ segSet b c ∧ w ∉ segSet c a) (Classical.propDecidable _)
    (fun _ => loopWind (fun t => polyLoop 3 f t - w)) (fun _ => 0)

private lemma triWind_angle_sum {a b c : ℂ} {z : EuclideanSpace ℝ (Fin 2)}
    (hab : toComplexVec z ∉ segSet a b) (hbc : toComplexVec z ∉ segSet b c)
    (hca : toComplexVec z ∉ segSet c a) :
    2 * Real.pi * (triWind a b c z : ℝ) =
      Complex.arg ((b - toComplexVec z) / (a - toComplexVec z)) +
        Complex.arg ((c - toComplexVec z) / (b - toComplexVec z)) +
        Complex.arg ((a - toComplexVec z) / (c - toComplexVec z)) := by
  have hall : toComplexVec z ∉ segSet a b ∧ toComplexVec z ∉ segSet b c ∧
      toComplexVec z ∉ segSet c a := ⟨hab, hbc, hca⟩
  set f : ℕ → ℂ := fun j => if j % 3 = 0 then a else if j % 3 = 1 then b else c
  have hz : ∀ j < 3, toComplexVec z ∉ segSet (f j) (f (j + 1)) := by
    intro j hj
    rcases j with _ | _ | _ | j
    · exact hab
    · exact hbc
    · exact hca
    · omega
  simp only [triWind, dif_pos hall]
  rw [polyLoop_wind_sum (by norm_num : 0 < 3) (v := f) rfl hz,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rfl

private lemma segSet_volume_zero (a b : ℂ) :
    MeasureTheory.volume {z : EuclideanSpace ℝ (Fin 2) | toComplexVec z ∈ segSet a b} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hεp : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set L := ‖b - a‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi * L ^ 2 / (ε : ℝ))
  set N := max M 1
  have hNp : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_right M 1)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNp
  set rad := L / (N : ℝ)
  have hcov : {z : EuclideanSpace ℝ (Fin 2) | toComplexVec z ∈ segSet a b} ⊆
      ⋃ j : Fin (N + 1), Metric.closedBall
        (ofComplexVec (((1 - (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * a +
          (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * b)) rad := by
    rintro z ⟨u, hu, hzu⟩
    set k := min ⌊u * (N : ℝ)⌋₊ N
    refine Set.mem_iUnion.2 ⟨⟨k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← toComplexVec_norm, toComplexVec_sub,
      toComplexVec_ofComplexVec, hzu,
      show (((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b) -
        (((1 - (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * a + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) * b) =
        ((u - (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * (b - a) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have huk : |u - (k : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · have hkl : ⌊u * (N : ℝ)⌋₊ < N :=
          (Nat.floor_lt (mul_nonneg hu.1 hNr.le)).2 (by nlinarith)
        have hk_eq : k = ⌊u * (N : ℝ)⌋₊ := Nat.min_eq_left hkl.le
        have hnn : 0 ≤ u - (⌊u * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) :=
          sub_nonneg.2 ((div_le_iff₀ hNr).2 (Nat.floor_le (mul_nonneg hu.1 hNr.le)))
        rw [hk_eq, abs_of_nonneg hnn, sub_le_iff_le_add,
          show 1 / (N : ℝ) + (⌊u * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) =
            ((⌊u * (N : ℝ)⌋₊ : ℝ) + 1) / (N : ℝ) by ring, le_div_iff₀ hNr]
        linarith [Nat.lt_floor_add_one (u * (N : ℝ))]
      · simp [k, div_self hNr.ne']
    calc |u - (k : ℝ) / (N : ℝ)| * L ≤ (1 / (N : ℝ)) * L :=
          mul_le_mul_of_nonneg_right huk (norm_nonneg _)
      _ = rad := by simp [rad, div_eq_mul_inv, mul_comm]
  calc MeasureTheory.volume {z | toComplexVec z ∈ segSet a b}
      ≤ ∑ j : Fin (N + 1), MeasureTheory.volume (Metric.closedBall
          (ofComplexVec (((1 - (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * a +
            (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * b)) rad) :=
        (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
    _ = ENNReal.ofReal (((N : ℝ) + 1) * (Real.pi * rad ^ 2)) := by
        simp only [closedBall_fin_two_eq _ (show 0 ≤ rad by positivity), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (N + 1))]
        push_cast; rfl
    _ ≤ 0 + ε := by
        rw [zero_add]
        have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
          linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hNp]
        have hlt : ((N : ℝ) + 1) * (Real.pi * rad ^ 2) < (ε : ℝ) :=
          calc ((N : ℝ) + 1) * (Real.pi * (L / (N : ℝ)) ^ 2)
              ≤ 2 * (N : ℝ) * (Real.pi * (L / (N : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_right hN1 (by positivity)
            _ = 2 * Real.pi * L ^ 2 / (N : ℝ) := by field_simp
            _ < (ε : ℝ) := (div_lt_iff₀ hNr).2 (by
                have hMN : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (le_max_left M 1)
                nlinarith [(div_lt_iff₀ hεp).1 hM])
        exact (ENNReal.ofReal_le_ofReal hlt.le).trans_eq ENNReal.ofReal_coe_nnreal

private lemma unitSimplex_volume :
    MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 2) |
      0 < p.ofLp 0 ∧ 0 < p.ofLp 1 ∧ p.ofLp 0 + p.ofLp 1 < 1} = ENNReal.ofReal (1 / 2) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | 0 < p.ofLp 0 ∧ 0 < p.ofLp 1 ∧ p.ofLp 0 + p.ofLp 1 < 1}
  have hSm : MeasurableSet S :=
    (isOpen_Ioi.preimage (ofLp_continuous 0)).measurableSet.inter
      ((isOpen_Ioi.preimage (ofLp_continuous 1)).measurableSet.inter
        (isOpen_Iio.preimage ((ofLp_continuous 0).add (ofLp_continuous 1))).measurableSet)
  set T : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
  have hpre : (fun q : ℝ × ℝ => planeVec q.1 q.2) ⁻¹' S = T := rfl
  rw [← prod_to_euclid2_mp.measure_preimage hSm.nullMeasurableSet, hpre,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply (hpre ▸ hSm.preimage prod_to_euclid2_mp.measurable)]
  have hslice : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' T) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (1 - s)) x := fun x => by
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx,
        show Prod.mk x ⁻¹' T = Set.Ioo 0 (1 - x) from Set.ext fun _ =>
          ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩,
        Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx,
        show Prod.mk x ⁻¹' T = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨h1, _, h3⟩ =>
          hx ⟨h1, by linarith⟩,
        MeasureTheory.measure_empty]
  simp_rw [hslice]
  have hint_ioo : MeasureTheory.IntegrableOn (fun x : ℝ => 1 - x) (Set.Ioo 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioo,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ioo
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx =>
        sub_nonneg.2 hx.2.le),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma triWind_integrals (a b c : ℂ) :
    MeasureTheory.Integrable (fun z => (triWind a b c z : ℝ)) MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun z => |(triWind a b c z : ℝ)|) MeasureTheory.volume ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), (triWind a b c z : ℝ)) =
        (1 / 2) * (starRingEnd ℂ (b - a) * (c - a)).im ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), |(triWind a b c z : ℝ)|) =
        (1 / 2) * |(starRingEnd ℂ (b - a) * (c - a)).im| := by
  set u := b - a
  set v := c - a
  set D : ℝ := (starRingEnd ℂ u * v).im
  have hD : D = u.re * v.im - u.im * v.re := by simp [D, Complex.mul_im]; ring
  have hnull : MeasureTheory.volume
      ({z : EuclideanSpace ℝ (Fin 2) | toComplexVec z ∈ segSet a b} ∪
        {z | toComplexVec z ∈ segSet b c} ∪ {z | toComplexVec z ∈ segSet c a}) = 0 :=
    MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null (segSet_volume_zero a b) (segSet_volume_zero b c))
      (segSet_volume_zero c a)
  by_cases hD0 : D = 0
  · have hae0 : ∀ᵐ z : EuclideanSpace ℝ (Fin 2), triWind a b c z = 0 := by
      by_cases hu0 : u = 0
      · have hba : b = a := sub_eq_zero.1 hu0
        refine (ae_notMem hnull).mono fun z hz => ?_
        have hab : toComplexVec z ∉ segSet a b := fun h => hz (Or.inl (Or.inl h))
        have hbc : toComplexVec z ∉ segSet b c := fun h => hz (Or.inl (Or.inr h))
        have hca : toComplexVec z ∉ segSet c a := fun h => hz (Or.inr h)
        have hsum := triWind_angle_sum hab hbc hca
        subst b
        have hne : a - toComplexVec z ≠ 0 := fun h =>
          hab ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub_eq_zero.1 h]⟩
        have hsym : toComplexVec z ∉ segSet a c := fun ⟨s, hs, hzs⟩ =>
          hca ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rw [hzs]; push_cast; ring⟩
        rw [div_self hne, Complex.arg_one, seg_arg_neg hsym] at hsum
        exact_mod_cast mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne'
          (show 2 * Real.pi * (triWind a a c z : ℝ) = 2 * Real.pi * 0 by linarith)
      · set Lset : Set (EuclideanSpace ℝ (Fin 2)) :=
          {z | ((toComplexVec z - a) * starRingEnd ℂ (Complex.I * u)).re = 0}
        have hL0 : MeasureTheory.volume Lset = 0 := by
          have hsub : Lset ⊆ ⋃ n : ℕ, {z : EuclideanSpace ℝ (Fin 2) |
              toComplexVec z ∈ segSet (a - (((n : ℝ) + 1 : ℝ) : ℂ) * u)
                (a + (((n : ℝ) + 1 : ℝ) : ℂ) * u)} := fun z hzl => by
            change ((toComplexVec z - a) * starRingEnd ℂ (Complex.I * u)).re = 0 at hzl
            have hcr : (toComplexVec z - a).re * (-u.im) + (toComplexVec z - a).im * u.re = 0 := by
              simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im,
                Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
                Complex.conj_re, Complex.conj_im] at hzl
              linarith
            have hns : 0 < u.re ^ 2 + u.im ^ 2 := by
              simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.2 hu0
            set t := ((toComplexVec z - a).re * u.re + (toComplexVec z - a).im * u.im) /
              (u.re ^ 2 + u.im ^ 2)
            have hza : toComplexVec z = a + (t : ℂ) * u := by
              have hre_s : (toComplexVec z - a).re = (toComplexVec z).re - a.re := rfl
              have him_s : (toComplexVec z - a).im = (toComplexVec z).im - a.im := rfl
              apply Complex.ext
              · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, t]
                exact eq_add_of_sub_eq' (show (toComplexVec z).re - a.re =
                  ((toComplexVec z - a).re * u.re + (toComplexVec z - a).im * u.im) /
                    (u.re ^ 2 + u.im ^ 2) * u.re by
                  rw [div_mul_eq_mul_div, eq_div_iff hns.ne']
                  linear_combination -u.im * hcr + (u.re ^ 2 + u.im ^ 2) * hre_s.symm)
              · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero, t]
                exact eq_add_of_sub_eq' (show (toComplexVec z).im - a.im =
                  ((toComplexVec z - a).re * u.re + (toComplexVec z - a).im * u.im) /
                    (u.re ^ 2 + u.im ^ 2) * u.im by
                  rw [div_mul_eq_mul_div, eq_div_iff hns.ne']
                  linear_combination u.re * hcr + (u.re ^ 2 + u.im ^ 2) * him_s.symm)
            obtain ⟨n, hn⟩ := exists_nat_ge |t|
            have htb : |t| ≤ (n : ℝ) + 1 := hn.trans (by linarith)
            refine Set.mem_iUnion.2 ⟨n, (t + ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)),
              ⟨div_nonneg (by linarith [(abs_le.1 htb).1]) (by positivity),
                (div_le_one (by positivity)).2 (by linarith [(abs_le.1 htb).2])⟩, ?_⟩
            have hRp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            rw [hza]; push_cast; field_simp; ring
          exact MeasureTheory.measure_mono_null hsub
            (MeasureTheory.measure_iUnion_null fun _ => segSet_volume_zero _ _)
        refine (ae_notMem (MeasureTheory.measure_union_null hnull hL0)).mono fun z hz => ?_
        have hnz : toComplexVec z ∉ segSet a b ∧ toComplexVec z ∉ segSet b c ∧
            toComplexVec z ∉ segSet c a :=
          ⟨fun h => hz (Or.inl (Or.inl (Or.inl h))), fun h => hz (Or.inl (Or.inl (Or.inr h))),
            fun h => hz (Or.inl (Or.inr h))⟩
        set q : ℝ := ((toComplexVec z - a) * starRingEnd ℂ (Complex.I * u)).re
        have hqne : q ≠ 0 := fun h => hz (Or.inr h)
        simp only [triWind, dif_pos hnz]
        set f : ℕ → ℂ := fun j => if j % 3 = 0 then a else if j % 3 = 1 then b else c
        have hval : ∀ j : ℕ, ((f j - toComplexVec z) * starRingEnd ℂ (Complex.I * u)).re = -q :=
          fun j => by
            have hveq : (v * starRingEnd ℂ (Complex.I * u)).re = 0 := by
              have hD' : (starRingEnd ℂ u * v).im = 0 := hD0
              simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im,
                Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
                Complex.conj_re, Complex.conj_im] at hD' ⊢
              linarith
            have hueq : (u * starRingEnd ℂ (Complex.I * u)).re = 0 := by
              simp [Complex.mul_re]; ring
            rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h0 | h1 | h2
            · simp only [f, h0, if_true, q]
              rw [show a - toComplexVec z = -(toComplexVec z - a) by ring, neg_mul, Complex.neg_re]
            · have hfj : f j = a + u := by
                dsimp only [f, u]; rw [if_neg (by omega), if_pos h1]; ring
              rw [hfj, show a + u - toComplexVec z = u - (toComplexVec z - a) by ring,
                sub_mul, Complex.sub_re, hueq, zero_sub]
            · have hfj : f j = a + v := by
                dsimp only [f, v]; rw [if_neg (by omega), if_neg (by omega)]; ring
              rw [hfj, show a + v - toComplexVec z = v - (toComplexVec z - a) by ring,
                sub_mul, Complex.sub_re, hveq, zero_sub]
        have hpv : ∀ t : ℝ,
            ((polyLoop 3 f t - toComplexVec z) * starRingEnd ℂ (Complex.I * u)).re = -q :=
          fun t => by
            set j := ⌊t * (3 : ℝ) / (2 * Real.pi)⌋₊
            set w := t * (3 : ℝ) / (2 * Real.pi) - (j : ℝ)
            rw [show polyLoop 3 f t - toComplexVec z =
                ((1 - w : ℝ) : ℂ) * (f j - toComplexVec z) +
                  (w : ℂ) * (f (j + 1) - toComplexVec z) by
              change (((1 - w : ℝ) : ℂ) * f j + (w : ℂ) * f (j + 1)) - _ = _; push_cast; ring,
              add_mul, mul_assoc, mul_assoc, Complex.add_re, Complex.re_ofReal_mul,
              Complex.re_ofReal_mul, hval j, hval (j + 1)]; ring
        have hwn : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu0
        have hcl : polyLoop 3 f (2 * Real.pi) - toComplexVec z =
            polyLoop 3 f 0 - toComplexVec z := by
          simp [polyLoop, mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne', f]
        rcases lt_or_gt_of_ne hqne with hneg | hpos
        · exact loopWind_eq_zero_of_halfplane hwn
            ((polyLoop_continuousOn (by norm_num) f).sub continuousOn_const) hcl
            fun t _ => by rw [hpv t]; linarith
        · exact loopWind_eq_zero_of_halfplane (neg_ne_zero.2 hwn)
            ((polyLoop_continuousOn (by norm_num) f).sub continuousOn_const) hcl
            fun t _ => by rw [map_neg, mul_neg, Complex.neg_re, hpv t]; linarith
    have hae_r : ∀ᵐ z : EuclideanSpace ℝ (Fin 2), (triWind a b c z : ℝ) = 0 :=
      hae0.mono fun _ h => by simp [h]
    have hae_a : ∀ᵐ z : EuclideanSpace ℝ (Fin 2), |(triWind a b c z : ℝ)| = 0 :=
      hae0.mono fun _ h => by simp [h]
    exact ⟨(MeasureTheory.integrable_zero _ _ MeasureTheory.volume).congr
        (Filter.EventuallyEq.symm hae_r),
      (MeasureTheory.integrable_zero _ _ MeasureTheory.volume).congr
        (Filter.EventuallyEq.symm hae_a),
      by rw [MeasureTheory.integral_congr_ae hae_r, MeasureTheory.integral_zero, hD0, mul_zero],
      by rw [MeasureTheory.integral_congr_ae hae_a, MeasureTheory.integral_zero, hD0, abs_zero,
        mul_zero]⟩
  · set L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun p => p.ofLp 0 • ofComplexVec u + p.ofLp 1 • ofComplexVec v
        map_add' := fun _ _ => by apply euclid2_ext <;> simp [ofComplexVec, planeVec] <;> ring
        map_smul' := fun _ _ => by apply euclid2_ext <;> simp [ofComplexVec, planeVec] <;> ring }
    have hLdet : LinearMap.det L = D := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      have hM : ∀ i j : Fin 2, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L i j =
          (L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)).ofLp i := fun _ _ => by
        simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      have he0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) = planeVec 1 0 :=
        euclid2_ext (by simp [EuclideanSpace.basisFun_apply, planeVec])
          (by simp [EuclideanSpace.basisFun_apply, planeVec])
      have he1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) = planeVec 0 1 :=
        euclid2_ext (by simp [EuclideanSpace.basisFun_apply, planeVec])
          (by simp [EuclideanSpace.basisFun_apply, planeVec])
      rw [hM 0 0, hM 0 1, hM 1 0, hM 1 1, he0, he1]
      change (L (planeVec 1 0)).ofLp 0 * (L (planeVec 0 1)).ofLp 1 -
        (L (planeVec 0 1)).ofLp 0 * (L (planeVec 1 0)).ofLp 1 = (starRingEnd ℂ u * v).im
      simp [L, ofComplexVec, planeVec, Complex.mul_im]; ring
    set S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | 0 < p.ofLp 0 ∧ 0 < p.ofLp 1 ∧ p.ofLp 0 + p.ofLp 1 < 1}
    set T : Set (EuclideanSpace ℝ (Fin 2)) := (fun p => ofComplexVec a + L p) '' S
    have hT_vol : MeasureTheory.volume T = ENNReal.ofReal ((1 / 2) * |D|) := by
      have hTe : T = (fun w => -ofComplexVec a + w) ⁻¹' (L '' S) := by
        ext z; simp only [T, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨p, hp, hzp⟩ => ⟨p, hp, by rw [← hzp, neg_add_cancel_left]⟩,
          fun ⟨p, hp, hzp⟩ => ⟨p, hp, by
            have := congrArg (ofComplexVec a + ·) hzp
            simpa [add_neg_cancel_left] using this⟩⟩
      rw [hTe, MeasureTheory.measure_preimage_add,
        MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume L S,
        hLdet, unitSimplex_volume, mul_comm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hSm : MeasurableSet S :=
      (isOpen_Ioi.preimage (ofLp_continuous 0)).measurableSet.inter
        ((isOpen_Ioi.preimage (ofLp_continuous 1)).measurableSet.inter
          (isOpen_Iio.preimage ((ofLp_continuous 0).add (ofLp_continuous 1))).measurableSet)
    have hLinj : Function.Injective L :=
      LinearMap.ker_eq_bot.1 (L.isUnit_iff_ker_eq_bot.1
        (LinearMap.isUnit_iff_isUnit_det L |>.2 (isUnit_iff_ne_zero.2 (hLdet ▸ hD0))))
    have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hLinj
    have hTm : MeasurableSet T := by
      set e := (LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩).toContinuousLinearEquiv
      have hTeq : T = (fun z => e.symm (z - ofComplexVec a)) ⁻¹' S := Set.ext fun z =>
        ⟨fun ⟨p, hp, hzp⟩ => by
          dsimp only at hzp ⊢; rw [← hzp, Set.mem_preimage, add_sub_cancel_left]
          change e.symm (e p) ∈ S; rwa [e.symm_apply_apply],
          fun hz => ⟨e.symm (z - ofComplexVec a), hz, by
            change ofComplexVec a + e (e.symm (z - ofComplexVec a)) = z
            rw [e.apply_symm_apply, add_sub_cancel]⟩⟩
      rw [hTeq]
      exact hSm.preimage (e.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
    set sgn : ℝ := if 0 < D then 1 else -1
    have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2),
        (triWind a b c z : ℝ) = T.indicator (fun _ => sgn) z :=
      (ae_notMem hnull).mono fun z hz => by
        have hab : toComplexVec z ∉ segSet a b := fun h => hz (Or.inl (Or.inl h))
        have hbc : toComplexVec z ∉ segSet b c := fun h => hz (Or.inl (Or.inr h))
        have hca : toComplexVec z ∉ segSet c a := fun h => hz (Or.inr h)
        obtain ⟨p, hp⟩ := hLsurj (z - ofComplexVec a)
        set s := p.ofLp 0
        set t := p.ofLp 1
        have hzt : toComplexVec z = a + (s : ℂ) * u + (t : ℂ) * v := by
          rw [eq_add_of_sub_eq' hp.symm, toComplexVec_add, toComplexVec_ofComplexVec]
          simp [L, s, t, toComplexVec_add, toComplexVec_smul, toComplexVec_ofComplexVec, add_assoc]
        have hTiff : z ∈ T ↔ 0 < s ∧ 0 < t ∧ s + t < 1 :=
          ⟨fun ⟨q, hq, hzq⟩ => by
            have : q = p := hLinj ((eq_sub_of_add_eq' hzq).trans hp.symm)
            simpa [S, s, t, this] using hq,
            fun hst => ⟨p, hst, (eq_add_of_sub_eq' hp.symm).symm⟩⟩
        by_cases hin : 0 < s ∧ 0 < t ∧ s + t < 1
        · rw [Set.indicator_of_mem (hTiff.2 hin)]
          have hsum := triWind_angle_sum hab hbc hca
          have hdiv_im : ∀ w₁ w₂ : ℂ,
              (w₁ / w₂).im = (w₁ * starRingEnd ℂ w₂).im / Complex.normSq w₂ := fun w₁ w₂ => by
            rw [Complex.div_im]; simp [Complex.mul_im]; ring
          have ha_ne : a - toComplexVec z ≠ 0 := fun h =>
            hab ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub_eq_zero.1 h]⟩
          have hb_ne : b - toComplexVec z ≠ 0 := fun h =>
            hbc ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub_eq_zero.1 h]⟩
          have hc_ne : c - toComplexVec z ≠ 0 := fun h =>
            hca ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub_eq_zero.1 h]⟩
          have hi1 : ((b - toComplexVec z) * starRingEnd ℂ (a - toComplexVec z)).im = t * D := by
            rw [show b - toComplexVec z = ((1 - s : ℝ) : ℂ) * u - (t : ℂ) * v by
                rw [hzt]; simp [u, v]; ring,
              show a - toComplexVec z = -((s : ℂ) * u + (t : ℂ) * v) by rw [hzt]; ring]
            simp [hD, Complex.mul_im]; ring
          have hi2 : ((c - toComplexVec z) * starRingEnd ℂ (b - toComplexVec z)).im =
              (1 - s - t) * D := by
            rw [show c - toComplexVec z = -((s : ℂ) * u) + ((1 - t : ℝ) : ℂ) * v by
                rw [hzt]; simp [u, v]; ring,
              show b - toComplexVec z = ((1 - s : ℝ) : ℂ) * u - (t : ℂ) * v by
                rw [hzt]; simp [u, v]; ring]
            simp [hD, Complex.mul_im]; ring
          have hi3 : ((a - toComplexVec z) * starRingEnd ℂ (c - toComplexVec z)).im = s * D := by
            rw [show a - toComplexVec z = -((s : ℂ) * u + (t : ℂ) * v) by rw [hzt]; ring,
              show c - toComplexVec z = -((s : ℂ) * u) + ((1 - t : ℝ) : ℂ) * v by
                rw [hzt]; simp [u, v]; ring]
            simp [hD, Complex.mul_im]; ring
          set k : ℤ := triWind a b c z
          have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
          rcases lt_or_gt_of_ne hD0 with hDn | hDp
          · have han : ∀ w : ℂ, w.im < 0 → w.arg ∈ Set.Ioo (-Real.pi) 0 := fun w hw =>
              ⟨Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.2 hw⟩
            have a1 := han _ (by
              rw [hdiv_im, hi1]
              exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hin.2.1 hDn)
                (Complex.normSq_pos.2 ha_ne))
            have a2 := han _ (by
              rw [hdiv_im, hi2]
              exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hin.2.2]) hDn)
                (Complex.normSq_pos.2 hb_ne))
            have a3 := han _ (by
              rw [hdiv_im, hi3]
              exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hin.1 hDn)
                (Complex.normSq_pos.2 hc_ne))
            have i1 : (-2 : ℤ) < k := by
              exact_mod_cast (mul_lt_mul_iff_right₀ h2p).1
                (show 2 * Real.pi * (-2 : ℝ) < 2 * Real.pi * (k : ℝ) by
                  linarith [a1.1, a2.1, a3.1, hsum, Real.pi_pos])
            have i2 : k < (0 : ℤ) := by
              exact_mod_cast (mul_lt_mul_iff_right₀ h2p).1
                (show 2 * Real.pi * (k : ℝ) < 2 * Real.pi * 0 by linarith [a1.2, a2.2, a3.2, hsum])
            have hk1 : k = -1 := by omega
            change (k : ℝ) = sgn; rw [hk1]; simp [sgn, not_lt.2 hDn.le]
          · have hap : ∀ w : ℂ, 0 < w.im → w.arg ∈ Set.Ioo 0 Real.pi := fun w hw =>
              ⟨by
                have hnn : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 (le_of_lt hw)
                exact lt_of_le_of_ne hnn fun h0 => by
                  have := Complex.arg_eq_zero_iff.1 h0.symm; linarith [this.2],
                lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi => by
                  linarith [(Complex.arg_eq_pi_iff.1 hpi).2]⟩
            have a1 := hap _ (by
              rw [hdiv_im, hi1]
              exact div_pos (mul_pos hin.2.1 hDp) (Complex.normSq_pos.2 ha_ne))
            have a2 := hap _ (by
              rw [hdiv_im, hi2]
              exact div_pos (mul_pos (by linarith [hin.2.2]) hDp) (Complex.normSq_pos.2 hb_ne))
            have a3 := hap _ (by
              rw [hdiv_im, hi3]
              exact div_pos (mul_pos hin.1 hDp) (Complex.normSq_pos.2 hc_ne))
            have i1 : (0 : ℤ) < k := by
              exact_mod_cast (mul_lt_mul_iff_right₀ h2p).1
                (show 2 * Real.pi * 0 < 2 * Real.pi * (k : ℝ) by linarith [a1.1, a2.1, a3.1, hsum])
            have i2 : k < (2 : ℤ) := by
              exact_mod_cast (mul_lt_mul_iff_right₀ h2p).1
                (show 2 * Real.pi * (k : ℝ) < 2 * Real.pi * 2 by
                  linarith [a1.2, a2.2, a3.2, hsum, Real.pi_pos])
            have hk1 : k = 1 := by omega
            change (k : ℝ) = sgn; rw [hk1]; simp [sgn, hDp]
        · rw [Set.indicator_of_notMem (mt hTiff.1 hin)]
          have hout : s < 0 ∨ t < 0 ∨ 1 < s + t := by
            by_contra hno
            have hs0 : 0 ≤ s := not_lt.1 fun h => hno (Or.inl h)
            have ht0 : 0 ≤ t := not_lt.1 fun h => hno (Or.inr (Or.inl h))
            have hst : s + t ≤ 1 := not_lt.1 fun h => hno (Or.inr (Or.inr h))
            rcases eq_or_lt_of_le hs0 with hsz | hsp
            · exact hca ⟨1 - t, ⟨by linarith, by linarith⟩, by
                rw [hzt, ← hsz]; simp [v]; ring⟩
            · rcases eq_or_lt_of_le ht0 with htz | htp
              · exact hab ⟨s, ⟨hsp.le, by linarith⟩, by
                  rw [hzt, ← htz]; simp [u]; ring⟩
              · rcases eq_or_lt_of_le hst with heq | hlt
                · exact hbc ⟨t, ⟨htp.le, by linarith⟩, by
                    rw [hzt, show s = 1 - t by linarith]; simp [u, v]; ring⟩
                · exact hin ⟨hsp, htp, hlt⟩
          have hall : toComplexVec z ∉ segSet a b ∧ toComplexVec z ∉ segSet b c ∧
              toComplexVec z ∉ segSet c a := ⟨hab, hbc, hca⟩
          simp only [triWind, dif_pos hall, Int.cast_eq_zero]
          set f : ℕ → ℂ := fun j => if j % 3 = 0 then a else if j % 3 = 1 then b else c
          have hmk : ∀ (α β : ℝ), 0 < α * (-s) + β * (-t) →
              0 < α * (1 - s) + β * (-t) → 0 < α * (-s) + β * (1 - t) →
              ∃ n : ℂ, n ≠ 0 ∧
                ∀ j : ℕ, 0 < ((f j - toComplexVec z) * starRingEnd ℂ n).re := by
            intro α β h0 h1 h2
            set n₀ : ℂ := ⟨α * v.im - β * u.im, -α * v.re + β * u.re⟩
            have hn₀ : ∀ x y : ℝ, (((x : ℂ) * u + (y : ℂ) * v) * starRingEnd ℂ n₀).re =
                D * (α * x + β * y) := fun x y => by simp [n₀, hD, Complex.mul_re]; ring
            set n : ℂ := if 0 < D then n₀ else -n₀
            have hpxy : ∀ x y : ℝ, 0 < α * x + β * y →
                0 < (((x : ℂ) * u + (y : ℂ) * v) * starRingEnd ℂ n).re := fun x y hxy => by
              by_cases hDp : 0 < D
              · simp only [n, if_pos hDp, hn₀]; exact mul_pos hDp hxy
              · have hDn : D < 0 := lt_of_le_of_ne (not_lt.1 hDp) hD0
                simp only [n, if_neg hDp, map_neg, mul_neg, Complex.neg_re, hn₀]; nlinarith
            have hnn : n ≠ 0 := fun h => by
              have := hpxy (-s) (-t) h0; rw [h, map_zero, mul_zero, Complex.zero_re] at this
              linarith
            refine ⟨n, hnn, fun j => ?_⟩
            rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with hm0 | hm1 | hm2
            · rw [show f j - toComplexVec z = ((-s : ℝ) : ℂ) * u + ((-t : ℝ) : ℂ) * v by
                simp [f, hm0, hzt]; ring]; exact hpxy (-s) (-t) h0
            · rw [show f j - toComplexVec z = ((1 - s : ℝ) : ℂ) * u + ((-t : ℝ) : ℂ) * v by
                simp [f, hm1, hzt, u]; ring]; exact hpxy (1 - s) (-t) h1
            · rw [show f j - toComplexVec z = ((-s : ℝ) : ℂ) * u + ((1 - t : ℝ) : ℂ) * v by
                simp [f, hm2, hzt, v]; ring]; exact hpxy (-s) (1 - t) h2
          obtain ⟨n, hnn, hpos⟩ : ∃ n : ℂ, n ≠ 0 ∧
              ∀ j : ℕ, 0 < ((f j - toComplexVec z) * starRingEnd ℂ n).re := by
            rcases hout with hsn | htn | hst
            · exact hmk 1 0 (by linarith) (by linarith) (by linarith)
            · exact hmk 0 1 (by linarith) (by linarith) (by linarith)
            · exact hmk (-1) (-1) (by linarith) (by linarith) (by linarith)
          refine loopWind_eq_zero_of_halfplane hnn
            ((polyLoop_continuousOn (by norm_num) f).sub continuousOn_const)
            (by simp [polyLoop, mul_div_cancel_left₀ _ (mul_pos two_pos Real.pi_pos).ne', f])
            fun τ hτ => ?_
          set s0 := τ * (3 : ℝ) / (2 * Real.pi)
          set j := ⌊s0⌋₊
          set w := s0 - (j : ℝ)
          have hw0 : 0 ≤ w := sub_nonneg.2 (Nat.floor_le
            (div_nonneg (mul_nonneg hτ.1 (by norm_num)) (by positivity)))
          have hw1 : w ≤ 1 := by linarith [Nat.lt_floor_add_one s0]
          rw [show polyLoop 3 f τ - toComplexVec z =
              ((1 - w : ℝ) : ℂ) * (f j - toComplexVec z) +
                (w : ℂ) * (f (j + 1) - toComplexVec z) by
            change (((1 - w : ℝ) : ℂ) * f j + (w : ℂ) * f (j + 1)) - _ = _; push_cast; ring,
            add_mul, mul_assoc, mul_assoc, Complex.add_re, Complex.re_ofReal_mul,
            Complex.re_ofReal_mul]
          have hp1 := hpos j
          have hp2 := hpos (j + 1)
          rcases eq_or_lt_of_le hw0 with hwz | hwp
          · rw [← hwz]; linarith
          · nlinarith
    have hae_abs : ∀ᵐ z : EuclideanSpace ℝ (Fin 2),
        |(triWind a b c z : ℝ)| = T.indicator (fun _ => (1 : ℝ)) z :=
      hae.mono fun z hz => by
        rw [hz]
        have hs1 : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
        by_cases hzt : z ∈ T <;> simp [hzt, hs1]
    have hTfin : MeasureTheory.volume T < ⊤ := by rw [hT_vol]; exact ENNReal.ofReal_lt_top
    have hTreal : (MeasureTheory.volume T).toReal = (1 / 2) * |D| := by
      rw [hT_vol, ENNReal.toReal_ofReal (by positivity)]
    refine ⟨((MeasureTheory.integrable_indicator_iff hTm).2
        (MeasureTheory.integrableOn_const hTfin.ne)).congr (Filter.EventuallyEq.symm hae),
      ((MeasureTheory.integrable_indicator_iff hTm).2
        (MeasureTheory.integrableOn_const hTfin.ne)).congr
          (Filter.EventuallyEq.symm hae_abs), ?_, ?_⟩
    · rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator hTm,
        MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, hTreal, smul_eq_mul]
      by_cases hDp : 0 < D
      · simp [sgn, if_pos hDp, abs_of_pos hDp]
      · simp [sgn, if_neg hDp,
          abs_of_neg (lt_of_le_of_ne (not_lt.1 hDp) hD0)]
    · rw [MeasureTheory.integral_congr_ae hae_abs, MeasureTheory.integral_indicator hTm,
        MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, hTreal, smul_eq_mul,
        mul_one]

/-! ### Pillar 1C: Dyadic shoelace L¹ theory, Fourier Parseval–Green, and scaling -/

private noncomputable def dyadicVert (r : ℝ) (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m j : ℕ) : ℂ :=
  toComplexVec (f (circleMk hr.le (2 * Real.pi * (j : ℝ) / ((2 ^ m : ℕ) : ℝ))))

private noncomputable def dyadicWind (r : ℝ) (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (loopWind (fun t => polyLoop (2 ^ m) (dyadicVert r hr f m) t - toComplexVec z) : ℝ)

private noncomputable def dyadicShoelace (r : ℝ) (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m : ℕ) : ℝ :=
  (1 / 2) * ∑ j ∈ Finset.range (2 ^ m),
    (starRingEnd ℂ (dyadicVert r hr f m j) * dyadicVert r hr f m (j + 1)).im

private lemma dyadicVert_closed {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    dyadicVert r hr f m (2 ^ m) = dyadicVert r hr f m 0 := by
  have hm : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [dyadicVert, mul_div_cancel_right₀ _ hm, Nat.cast_zero, mul_zero, zero_div]
  have h1 : circleMk hr.le (2 * Real.pi) = circleMk hr.le 0 := by
    simpa using circleMk_periodic hr.le 0
  rw [h1]

private lemma dyadicVert_double {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m j : ℕ) :
    dyadicVert r hr f (m + 1) (2 * j) = dyadicVert r hr f m j := by
  simp only [dyadicVert, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  congr 3
  have hm : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma dyadicVert_step_norm {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ‖dyadicVert r hr f m (j + 1) - dyadicVert r hr f m j‖ ≤
      (r * (2 * Real.pi / ((2 ^ m : ℕ) : ℝ))) ^ α := by
  have h2m : (2 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
  set h : ℝ := 2 * Real.pi / ((2 ^ m : ℕ) : ℝ)
  have hh0 : 0 < h := by positivity
  have hhpi : h ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ))]
    nlinarith [Real.pi_pos]
  have heq : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) =
      2 * Real.pi * (j : ℝ) / ((2 ^ m : ℕ) : ℝ) + h := by
    simp only [h, Nat.cast_add, Nat.cast_one]; ring
  simp only [dyadicVert, heq, ← toComplexVec_sub, toComplexVec_norm]
  exact (isHolderCurve_iff_shift hr hα f).1 hf _ h ⟨hh0, hhpi⟩

private lemma dyadicBadSet_volume_zero {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume
      (⋃ m : ℕ, ⋃ j : ℕ,
        ({z : EuclideanSpace ℝ (Fin 2) |
            toComplexVec z ∈ segSet 0 (dyadicVert r hr f m j)} ∪
          {z : EuclideanSpace ℝ (Fin 2) |
            toComplexVec z ∈
              segSet (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 1))} ∪
          {z : EuclideanSpace ℝ (Fin 2) |
            toComplexVec z ∈
              segSet (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 2))})) = 0 := by
  refine MeasureTheory.measure_iUnion_null fun m => MeasureTheory.measure_iUnion_null fun j => ?_
  have h1 := segSet_volume_zero 0 (dyadicVert r hr f m j)
  have h2 := segSet_volume_zero (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 1))
  have h3 := segSet_volume_zero (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 2))
  exact MeasureTheory.measure_union_null (MeasureTheory.measure_union_null h1 h2) h3

private lemma dyadicWind_eq_sum_tri {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    (fun z => dyadicWind r hr f m z) =ᵐ[MeasureTheory.volume]
      (fun z => ∑ j ∈ Finset.range (2 ^ m),
        (triWind 0 (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 1)) z : ℝ)) := by
  have hbad := dyadicBadSet_volume_zero hr f
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun z hz => ?_) hbad
  change ¬ (dyadicWind r hr f m z = _) at hz
  by_contra hnb
  apply hz
  have hnot : ∀ k : ℕ,
      toComplexVec z ∉ segSet 0 (dyadicVert r hr f m k) ∧
      toComplexVec z ∉ segSet (dyadicVert r hr f m k) (dyadicVert r hr f m (k + 1)) := by
    intro k
    refine ⟨fun h => hnb (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨k, Or.inl (Or.inl h)⟩⟩),
      fun h => hnb (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨k, Or.inl (Or.inr h)⟩⟩)⟩
  have hnot_rev : ∀ a b : ℂ, toComplexVec z ∉ segSet a b → toComplexVec z ∉ segSet b a := by
    intro a b hab ⟨u, hu, heq⟩
    exact hab ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by
      rw [heq, sub_sub_cancel, add_comm]⟩
  have hpoly := polyLoop_wind_sum (Nat.pos_of_ne_zero (by positivity : 2 ^ m ≠ 0))
    (dyadicVert_closed hr f m) (fun j _ => (hnot j).2)
  have hsum : 2 * Real.pi * ∑ j ∈ Finset.range (2 ^ m),
      (triWind 0 (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 1)) z : ℝ) =
      ∑ j ∈ Finset.range (2 ^ m),
        Complex.arg ((dyadicVert r hr f m (j + 1) - toComplexVec z) /
          (dyadicVert r hr f m j - toComplexVec z)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (2 ^ m),
        2 * Real.pi * (triWind 0 (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 1)) z : ℝ) =
          Complex.arg ((dyadicVert r hr f m (j + 1) - toComplexVec z) /
            (dyadicVert r hr f m j - toComplexVec z)) +
          (Complex.arg ((dyadicVert r hr f m j - toComplexVec z) / (0 - toComplexVec z)) -
            Complex.arg ((dyadicVert r hr f m (j + 1) - toComplexVec z) /
              (0 - toComplexVec z))) := by
      intro j _
      rw [triWind_angle_sum (hnot j).1 (hnot j).2 (hnot_rev _ _ (hnot (j + 1)).1),
        seg_arg_neg (hnot (j + 1)).1]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have htele : ∑ j ∈ Finset.range (2 ^ m),
        (Complex.arg ((dyadicVert r hr f m j - toComplexVec z) / (0 - toComplexVec z)) -
          Complex.arg ((dyadicVert r hr f m (j + 1) - toComplexVec z) /
            (0 - toComplexVec z))) = 0 := by
      rw [Finset.sum_range_sub', dyadicVert_closed hr f m, sub_self]
    rw [htele, add_zero]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2pi (by simpa only [dyadicWind] using hpoly.trans hsum.symm)

private lemma dyadicWind_integrable_and_shoelace {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    MeasureTheory.Integrable (dyadicWind r hr f m) MeasureTheory.volume ∧
      (∫ z : EuclideanSpace ℝ (Fin 2), dyadicWind r hr f m z) = dyadicShoelace r hr f m := by
  have hae := dyadicWind_eq_sum_tri hr f m
  have hint : MeasureTheory.Integrable
      (fun z => ∑ j ∈ Finset.range (2 ^ m),
        (triWind 0 (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 1)) z : ℝ))
      MeasureTheory.volume :=
    MeasureTheory.integrable_finsetSum _ fun j _ => (triWind_integrals _ _ _).1
  refine ⟨hint.congr hae.symm, ?_⟩
  rw [MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_finsetSum _ fun j _ => (triWind_integrals _ _ _).1]
  simp only [dyadicShoelace, (triWind_integrals _ _ _).2.2.1, sub_zero, Finset.mul_sum]

private lemma dyadicWind_zero_ae {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) :
    dyadicWind r hr f 0 =ᵐ[MeasureTheory.volume] 0 := by
  filter_upwards [dyadicWind_eq_sum_tri hr f 0,
    ae_notMem (segSet_volume_zero 0 (dyadicVert r hr f 0 0))] with z hz hns
  rw [hz]
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Pi.zero_apply]
  have h10 : dyadicVert r hr f 0 1 = dyadicVert r hr f 0 0 := dyadicVert_closed hr f 0
  rw [h10]
  have hrev : toComplexVec z ∉ segSet (dyadicVert r hr f 0 0) 0 := fun ⟨u, hu, heq⟩ =>
    hns ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by
      rw [heq, sub_sub_cancel, add_comm]⟩
  have hself : toComplexVec z ∉ segSet (dyadicVert r hr f 0 0) (dyadicVert r hr f 0 0) :=
    fun ⟨u, _, heq⟩ => hns ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [heq]; push_cast; ring⟩
  have htri := triWind_angle_sum hns hself hrev
  have hnz : dyadicVert r hr f 0 0 - toComplexVec z ≠ 0 := fun h =>
    hself ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [sub_eq_zero.1 h]⟩
  rw [div_self hnz, Complex.arg_one, seg_arg_neg hns] at htri
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2pi (by linarith)

private lemma dyadicWind_diff_ae {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    (fun z => dyadicWind r hr f (m + 1) z - dyadicWind r hr f m z) =ᵐ[MeasureTheory.volume]
      (fun z => ∑ j ∈ Finset.range (2 ^ m),
        (triWind (dyadicVert r hr f (m + 1) (2 * j))
          (dyadicVert r hr f (m + 1) (2 * j + 1))
          (dyadicVert r hr f (m + 1) (2 * j + 2)) z : ℝ)) := by
  have hbad := dyadicBadSet_volume_zero hr f
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun z hz => ?_) hbad
  change ¬ (dyadicWind r hr f (m + 1) z - dyadicWind r hr f m z = _) at hz
  by_contra hnb
  apply hz
  have hnot_rev : ∀ a b : ℂ, toComplexVec z ∉ segSet a b → toComplexVec z ∉ segSet b a := by
    intro a b hab ⟨u, hu, heq⟩
    exact hab ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by
      rw [heq, sub_sub_cancel, add_comm]⟩
  have hn1 : ∀ k : ℕ, toComplexVec z ∉
      segSet (dyadicVert r hr f (m + 1) k) (dyadicVert r hr f (m + 1) (k + 1)) := fun k h =>
    hnb (Set.mem_iUnion.2 ⟨m + 1, Set.mem_iUnion.2 ⟨k, Or.inl (Or.inr h)⟩⟩)
  have hn2 : ∀ k : ℕ, toComplexVec z ∉
      segSet (dyadicVert r hr f (m + 1) k) (dyadicVert r hr f (m + 1) (k + 2)) := fun k h =>
    hnb (Set.mem_iUnion.2 ⟨m + 1, Set.mem_iUnion.2 ⟨k, Or.inr h⟩⟩)
  have hn0 : ∀ j : ℕ, toComplexVec z ∉
      segSet (dyadicVert r hr f m j) (dyadicVert r hr f m (j + 1)) := fun j h =>
    hnb (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨j, Or.inl (Or.inr h)⟩⟩)
  have hp1 := polyLoop_wind_sum (by positivity : 0 < 2 ^ (m + 1))
    (dyadicVert_closed hr f (m + 1)) (fun k _ => hn1 k)
  have hp0 := polyLoop_wind_sum (by positivity : 0 < 2 ^ m)
    (dyadicVert_closed hr f m) (fun j _ => hn0 j)
  have hpair : ∀ N : ℕ, ∀ g : ℕ → ℝ,
      ∑ k ∈ Finset.range (2 * N), g k =
        ∑ j ∈ Finset.range N, (g (2 * j) + g (2 * j + 1)) := by
    intro N g
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        add_assoc]
  have hp1' : 2 * Real.pi * dyadicWind r hr f (m + 1) z =
      ∑ j ∈ Finset.range (2 ^ m),
        (Complex.arg ((dyadicVert r hr f (m + 1) (2 * j + 1) - toComplexVec z) /
            (dyadicVert r hr f (m + 1) (2 * j) - toComplexVec z)) +
          Complex.arg ((dyadicVert r hr f (m + 1) (2 * j + 2) - toComplexVec z) /
            (dyadicVert r hr f (m + 1) (2 * j + 1) - toComplexVec z))) := by
    rw [dyadicWind, hp1, show 2 ^ (m + 1) = 2 * 2 ^ m by ring, hpair]
  have hsum : 2 * Real.pi * ∑ j ∈ Finset.range (2 ^ m),
      (triWind (dyadicVert r hr f (m + 1) (2 * j))
        (dyadicVert r hr f (m + 1) (2 * j + 1))
        (dyadicVert r hr f (m + 1) (2 * j + 2)) z : ℝ) =
      2 * Real.pi * (dyadicWind r hr f (m + 1) z - dyadicWind r hr f m z) := by
    rw [Finset.mul_sum, mul_sub, hp1', dyadicWind, hp0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [triWind_angle_sum (hn1 (2 * j)) (hn1 (2 * j + 1)) (hnot_rev _ _ (hn2 (2 * j))),
      seg_arg_neg (hn2 (2 * j)),
      show 2 * j + 2 = 2 * (j + 1) by ring,
      dyadicVert_double hr f m (j + 1), dyadicVert_double hr f m j]
    ring
  exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hsum.symm

private lemma dyadicWind_diff_L1 {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) (m : ℕ) :
    (∫ z : EuclideanSpace ℝ (Fin 2), |dyadicWind r hr f (m + 1) z - dyadicWind r hr f m z|) ≤
      (1 / 2) * (Real.pi * r) ^ (2 * α) * ((2 : ℝ) ^ (1 - 2 * α)) ^ m := by
  have hae := dyadicWind_diff_ae hr f m
  have hae_abs : (fun z => |dyadicWind r hr f (m + 1) z - dyadicWind r hr f m z|)
      =ᵐ[MeasureTheory.volume]
      (fun z => |∑ j ∈ Finset.range (2 ^ m),
        (triWind (dyadicVert r hr f (m + 1) (2 * j))
          (dyadicVert r hr f (m + 1) (2 * j + 1))
          (dyadicVert r hr f (m + 1) (2 * j + 2)) z : ℝ)|) :=
    hae.mono fun z hz => congrArg abs hz
  rw [MeasureTheory.integral_congr_ae hae_abs]
  have hint_abs : ∀ j ∈ Finset.range (2 ^ m), MeasureTheory.Integrable
      (fun z => |(triWind (dyadicVert r hr f (m + 1) (2 * j))
        (dyadicVert r hr f (m + 1) (2 * j + 1))
        (dyadicVert r hr f (m + 1) (2 * j + 2)) z : ℝ)|) MeasureTheory.volume :=
    fun j _ => (triWind_integrals _ _ _).2.1
  have hle : (∫ z : EuclideanSpace ℝ (Fin 2),
      |∑ j ∈ Finset.range (2 ^ m),
        (triWind (dyadicVert r hr f (m + 1) (2 * j))
          (dyadicVert r hr f (m + 1) (2 * j + 1))
          (dyadicVert r hr f (m + 1) (2 * j + 2)) z : ℝ)|) ≤
      ∑ j ∈ Finset.range (2 ^ m),
        (1 / 2) * |(starRingEnd ℂ (dyadicVert r hr f (m + 1) (2 * j + 1) -
            dyadicVert r hr f (m + 1) (2 * j)) *
          (dyadicVert r hr f (m + 1) (2 * j + 2) -
            dyadicVert r hr f (m + 1) (2 * j))).im| := by
    calc _ ≤ ∫ z : EuclideanSpace ℝ (Fin 2), ∑ j ∈ Finset.range (2 ^ m),
            |(triWind (dyadicVert r hr f (m + 1) (2 * j))
              (dyadicVert r hr f (m + 1) (2 * j + 1))
              (dyadicVert r hr f (m + 1) (2 * j + 2)) z : ℝ)| := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (MeasureTheory.integrable_finsetSum _ hint_abs)
            (Filter.Eventually.of_forall fun _ => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
          rw [MeasureTheory.integral_finsetSum _ hint_abs]
          exact Finset.sum_congr rfl fun j _ => (triWind_integrals _ _ _).2.2.2
  refine hle.trans ?_
  have hstep : ∀ k : ℕ, ‖dyadicVert r hr f (m + 1) (k + 1) - dyadicVert r hr f (m + 1) k‖ ≤
      (r * (Real.pi / ((2 ^ m : ℕ) : ℝ))) ^ α := by
    intro k
    refine (dyadicVert_step_norm hr hα hf (Nat.succ_le_succ (Nat.zero_le m)) k).trans_eq ?_
    congr 2
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hm : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hterm : ∀ j ∈ Finset.range (2 ^ m),
      (1 / 2) * |(starRingEnd ℂ (dyadicVert r hr f (m + 1) (2 * j + 1) -
          dyadicVert r hr f (m + 1) (2 * j)) *
        (dyadicVert r hr f (m + 1) (2 * j + 2) -
          dyadicVert r hr f (m + 1) (2 * j))).im| ≤
      (1 / 2) * ((r * (Real.pi / ((2 ^ m : ℕ) : ℝ))) ^ α) ^ 2 := by
    intro j _
    set u := dyadicVert r hr f (m + 1) (2 * j + 1) - dyadicVert r hr f (m + 1) (2 * j)
    set v := dyadicVert r hr f (m + 1) (2 * j + 2) - dyadicVert r hr f (m + 1) (2 * j + 1)
    have huv : dyadicVert r hr f (m + 1) (2 * j + 2) - dyadicVert r hr f (m + 1) (2 * j) =
        u + v := by simp only [u, v]; ring
    have huu : (starRingEnd ℂ u * u).im = 0 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
    have him : (starRingEnd ℂ u * (u + v)).im = (starRingEnd ℂ u * v).im := by
      rw [mul_add, Complex.add_im, huu, zero_add]
    rw [huv, him]
    have h1 : |(starRingEnd ℂ u * v).im| ≤ ‖u‖ * ‖v‖ :=
      (Complex.abs_im_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
    have h2 : ‖u‖ * ‖v‖ ≤ ((r * (Real.pi / ((2 ^ m : ℕ) : ℝ))) ^ α) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hstep (2 * j)) (hstep (2 * j + 1)) (norm_nonneg _) (by positivity)
    linarith
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsq : ((r * (Real.pi / ((2 ^ m : ℕ) : ℝ))) ^ α) ^ 2 =
      (Real.pi * r) ^ (2 * α) * (((2 : ℝ) ^ (-(2 * α))) ^ m) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show α * (2 : ℕ) = 2 * α by push_cast; ring,
      show r * (Real.pi / ((2 ^ m : ℕ) : ℝ)) = (Real.pi * r) / ((2 : ℝ) ^ m) by
        rw [Nat.cast_pow, Nat.cast_ofNat]; ring,
      Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m),
      ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (m : ℝ) (-(2 * α)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
  rw [hsq]
  have hbase : (2 : ℝ) * (2 : ℝ) ^ (-(2 * α)) = (2 : ℝ) ^ (1 - 2 * α) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (-(2 * α)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * α)) by
      rw [Real.rpow_one], ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sub_eq_add_neg]
  have hpow : ((2 ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ (-(2 * α))) ^ m =
      ((2 : ℝ) ^ (1 - 2 * α)) ^ m := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, hbase]
  linear_combination (1 / 2) * (Real.pi * r) ^ (2 * α) * hpow

private lemma dyadicWind_tendsto_pt {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ Set.range f) :
    Filter.Tendsto (fun m : ℕ => dyadicWind r hr f m z)
      Filter.atTop (nhds (windingNumber r f z : ℝ)) := by
  have hfc : Continuous f := holder_continuous hr hα hf
  have hF : Continuous (fun t : ℝ => toComplexVec (f (circleMk hr.le t)) - toComplexVec z) := by
    have htc : Continuous toComplexVec := toComplexVec_continuous
    exact (htc.comp (hfc.comp (circleMk_continuous hr.le))).sub continuous_const
  have hnz : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < ‖toComplexVec (f (circleMk hr.le t)) - toComplexVec z‖ := by
    intro t _
    rw [← toComplexVec_sub, toComplexVec_norm, norm_pos_iff, sub_ne_zero]
    exact fun h => hz ⟨circleMk hr.le t, h⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hF.norm.continuousOn
  set δ : ℝ := ‖toComplexVec (f (circleMk hr.le t₀)) - toComplexVec z‖
  have hδ : 0 < δ := hnz t₀ ht₀
  have htend : Filter.Tendsto
      (fun m : ℕ => (r * (2 * Real.pi / ((2 : ℝ) ^ m))) ^ α) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Filter.Tendsto (fun m : ℕ => r * (2 * Real.pi / ((2 : ℝ) ^ m)))
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv, inv_pow, mul_assoc] using h1.const_mul (r * (2 * Real.pi))
    have h3 := (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp h2
    simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using h3
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 htend δ hδ)
  refine tendsto_atTop_of_eventually_const (i₀ := max M 1) fun m hm => ?_
  have hmM : M ≤ m := (le_max_left M 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
  have hsmall : (r * (2 * Real.pi / ((2 ^ m : ℕ) : ℝ))) ^ α < δ := by
    have := hM m hmM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← Nat.cast_ofNat,
      ← Nat.cast_pow] at this
    exact this
  rw [dyadicWind, windingNumber_eq_loopWind hr f hz]
  congr 1
  have hcl₀ : toComplexVec (f (circleMk hr.le (2 * Real.pi)) - z) =
      toComplexVec (f (circleMk hr.le 0) - z) := by
    rw [show circleMk hr.le (2 * Real.pi) = circleMk hr.le 0 by
      simpa using circleMk_periodic hr.le 0]
  have hcl₁ : polyLoop (2 ^ m) (dyadicVert r hr f m) (2 * Real.pi) - toComplexVec z =
      polyLoop (2 ^ m) (dyadicVert r hr f m) 0 - toComplexVec z := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [polyLoop, mul_div_cancel_left₀ _ h2pi, Nat.floor_natCast, sub_self, sub_zero,
      Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, zero_mul, zero_div,
      Nat.floor_zero, Nat.cast_zero, dyadicVert_closed hr f m]
  refine loopWind_close (by simpa only [toComplexVec_sub] using hF.continuousOn)
    ((polyLoop_continuousOn (by positivity) _).sub continuousOn_const) hcl₀ hcl₁ ?_
  intro t ht
  simp only [toComplexVec_sub]
  have hsub : (polyLoop (2 ^ m) (dyadicVert r hr f m) t - toComplexVec z) -
      (toComplexVec (f (circleMk hr.le t)) - toComplexVec z) =
      polyLoop (2 ^ m) (dyadicVert r hr f m) t - toComplexVec (f (circleMk hr.le t)) := by ring
  rw [hsub]
  set N : ℕ := 2 ^ m
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  have h2m : (2 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hm1
  set s : ℝ := t * (N : ℝ) / (2 * Real.pi)
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg ht.1 hNp.le) (by positivity)
  set j : ℕ := ⌊s⌋₊
  set u : ℝ := s - (j : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.2 (Nat.floor_le hs0)
  have hu1 : u ≤ 1 := by linarith [Nat.lt_floor_add_one s]
  have hconv : polyLoop N (dyadicVert r hr f m) t - toComplexVec (f (circleMk hr.le t)) =
      ((1 - u : ℝ) : ℂ) * (dyadicVert r hr f m j - toComplexVec (f (circleMk hr.le t))) +
      (u : ℂ) * (dyadicVert r hr f m (j + 1) - toComplexVec (f (circleMk hr.le t))) := by
    dsimp only [polyLoop]
    change ((1 - u : ℝ) : ℂ) * dyadicVert r hr f m j +
      (u : ℂ) * dyadicVert r hr f m (j + 1) - toComplexVec (f (circleMk hr.le t)) = _
    push_cast; ring
  set h : ℝ := 2 * Real.pi / (N : ℝ)
  have hhpi : h ≤ Real.pi := by
    rw [div_le_iff₀ hNp]; nlinarith [Real.pi_pos]
  have ht_eq : t = (j : ℝ) * h + u * h := by
    have : (j : ℝ) + u = s := add_sub_cancel _ _
    calc t = s * h := by simp only [s, h]; field_simp
      _ = ((j : ℝ) + u) * h := by rw [this]
      _ = (j : ℝ) * h + u * h := by ring
  have hd1 : ‖dyadicVert r hr f m j - toComplexVec (f (circleMk hr.le t))‖ ≤ (r * h) ^ α := by
    rw [dyadicVert, norm_sub_rev, ← toComplexVec_sub, toComplexVec_norm,
      show 2 * Real.pi * (j : ℝ) / (N : ℝ) = (j : ℝ) * h by simp only [h]; ring]
    refine (hf _ _).trans ?_
    rw [circlePathDist_circleMk hr]
    refine Real.rpow_le_rpow (mul_nonneg hr.le (arcDist_nonneg _ _))
      (mul_le_mul_of_nonneg_left ?_ hr.le) hα.le
    refine (arcDist_le_abs _ _).trans ?_
    rw [ht_eq, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hu0 (by positivity))]
    exact mul_le_of_le_one_left (by positivity) hu1
  have hd2 : ‖dyadicVert r hr f m (j + 1) - toComplexVec (f (circleMk hr.le t))‖ ≤ (r * h) ^ α := by
    rw [dyadicVert, ← toComplexVec_sub, toComplexVec_norm,
      show 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (N : ℝ) = ((j : ℝ) + 1) * h by
        simp only [h, Nat.cast_add, Nat.cast_one]; ring]
    refine (hf _ _).trans ?_
    rw [circlePathDist_circleMk hr]
    refine Real.rpow_le_rpow (mul_nonneg hr.le (arcDist_nonneg _ _))
      (mul_le_mul_of_nonneg_left ?_ hr.le) hα.le
    refine (arcDist_le_abs _ _).trans ?_
    rw [ht_eq, show ((j : ℝ) + 1) * h - ((j : ℝ) * h + u * h) = (1 - u) * h by ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 hu1) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hle : ‖polyLoop N (dyadicVert r hr f m) t - toComplexVec (f (circleMk hr.le t))‖ ≤
      (r * h) ^ α := by
    rw [hconv]
    calc _ ≤ ‖((1 - u : ℝ) : ℂ) * (dyadicVert r hr f m j -
              toComplexVec (f (circleMk hr.le t)))‖ +
            ‖(u : ℂ) * (dyadicVert r hr f m (j + 1) -
              toComplexVec (f (circleMk hr.le t)))‖ := norm_add_le _ _
      _ = (1 - u) * ‖dyadicVert r hr f m j - toComplexVec (f (circleMk hr.le t))‖ +
            u * ‖dyadicVert r hr f m (j + 1) - toComplexVec (f (circleMk hr.le t))‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.2 hu1), Real.norm_of_nonneg hu0]
      _ ≤ (1 - u) * (r * h) ^ α + u * (r * h) ^ α :=
          add_le_add (mul_le_mul_of_nonneg_left hd1 (sub_nonneg.2 hu1))
            (mul_le_mul_of_nonneg_left hd2 hu0)
      _ = (r * h) ^ α := by ring
  have hmin' : δ ≤ ‖toComplexVec (f (circleMk hr.le t)) - toComplexVec z‖ := hmin ht
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hsmall hmin')

private lemma holder_dyadic_master {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (_hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    MeasureTheory.Integrable (fun z => (windingNumber r f z : ℝ)) MeasureTheory.volume ∧
      ∀ m : ℕ, |enclosedArea r f - dyadicShoelace r hr f m| ≤
        (1 / 2) * (Real.pi * r) ^ (2 * α) / (1 - (2 : ℝ) ^ (1 - 2 * α)) *
          ((2 : ℝ) ^ (1 - 2 * α)) ^ m := by
  have hα : 0 < α := by linarith
  set q : ℝ := (2 : ℝ) ^ (1 - 2 * α)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C : ℝ := (1 / 2) * (Real.pi * r) ^ (2 * α)
  have hC0 : 0 ≤ C := by positivity
  set d : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k z => |dyadicWind r hr f (k + 1) z - dyadicWind r hr f k z|
  have hd_int : ∀ k : ℕ, MeasureTheory.Integrable (d k) MeasureTheory.volume := fun k =>
    ((dyadicWind_integrable_and_shoelace hr f (k + 1)).1.sub
      (dyadicWind_integrable_and_shoelace hr f k).1).abs
  have hd_nn : ∀ k z, 0 ≤ d k z := fun _ _ => abs_nonneg _
  have hd_sum : Summable (fun k : ℕ => ∫ z, d k z) :=
    Summable.of_nonneg_of_le (fun k => MeasureTheory.integral_nonneg (hd_nn k))
      (fun k => dyadicWind_diff_L1 hr hα hf k)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
  have hd_aem : ∀ k, AEMeasurable (fun z => ENNReal.ofReal (d k z)) MeasureTheory.volume :=
    fun k => (hd_int k).1.aemeasurable.ennreal_ofReal
  have hlint_fin : (∫⁻ z, ∑' k : ℕ, ENNReal.ofReal (d k z)) ≠ ⊤ := by
    rw [MeasureTheory.lintegral_tsum hd_aem]
    have heq : ∀ k, (∫⁻ z, ENNReal.ofReal (d k z)) = ENNReal.ofReal (∫ z, d k z) := fun k =>
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hd_int k)
        (Filter.Eventually.of_forall (hd_nn k))).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => MeasureTheory.integral_nonneg (hd_nn k)) hd_sum]
    exact ENNReal.ofReal_ne_top
  set B : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (∑' k : ℕ, ENNReal.ofReal (d k z)).toReal
  have hB_aem : MeasureTheory.AEStronglyMeasurable B MeasureTheory.volume :=
    (AEMeasurable.tsum hd_aem).ennreal_toReal.aestronglyMeasurable
  have hB_fin : ∀ᵐ z ∂MeasureTheory.volume, (∑' k : ℕ, ENNReal.ofReal (d k z)) ≠ ⊤ :=
    (MeasureTheory.ae_lt_top' (AEMeasurable.tsum hd_aem) hlint_fin).mono fun _ h => h.ne
  have hB_int : MeasureTheory.Integrable B MeasureTheory.volume := by
    refine ⟨hB_aem, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (MeasureTheory.lintegral_mono_ae ?_) (lt_top_iff_ne_top.2 hlint_fin)
    filter_upwards [hB_fin] with z hz
    simp only [B, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz, le_rfl]
  have hw0 := dyadicWind_zero_ae hr f
  have hdom : ∀ m : ℕ, ∀ᵐ z ∂MeasureTheory.volume, ‖dyadicWind r hr f m z‖ ≤ B z := by
    intro m
    filter_upwards [hw0, hB_fin] with z hz0 hzf
    rw [Real.norm_eq_abs]
    have htele : dyadicWind r hr f m z =
        ∑ k ∈ Finset.range m, (dyadicWind r hr f (k + 1) z - dyadicWind r hr f k z) := by
      rw [Finset.sum_range_sub (fun k => dyadicWind r hr f k z), hz0, Pi.zero_apply, sub_zero]
    rw [htele]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle_e : ENNReal.ofReal (∑ k ∈ Finset.range m, d k z) ≤
        ∑' k : ℕ, ENNReal.ofReal (d k z) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hd_nn k z]
      exact ENNReal.sum_le_tsum (Finset.range m)
    simpa [B, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hd_nn k z)] using
      (ENNReal.toReal_mono hzf hle_e)
  have hpt : ∀ᵐ z ∂MeasureTheory.volume,
      Filter.Tendsto (fun m : ℕ => dyadicWind r hr f m z)
        Filter.atTop (nhds (windingNumber r f z : ℝ)) := by
    filter_upwards [ae_notMem (holder_range_volume_zero hr hα₁ hf)] with z hz
    exact dyadicWind_tendsto_pt hr hα hf hz
  have hw_asm : MeasureTheory.AEStronglyMeasurable
      (fun z => (windingNumber r f z : ℝ)) MeasureTheory.volume :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun m => (dyadicWind_integrable_and_shoelace hr f m).1.1) hpt
  have hw_int : MeasureTheory.Integrable
      (fun z => (windingNumber r f z : ℝ)) MeasureTheory.volume :=
    hB_int.mono' hw_asm (by
      filter_upwards [hpt, MeasureTheory.ae_all_iff.2 hdom] with z hzt hzd
      exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hzt)
        (Filter.Eventually.of_forall hzd))
  have hS_tend : Filter.Tendsto (fun m : ℕ => dyadicShoelace r hr f m)
      Filter.atTop (nhds (enclosedArea r f)) := by
    have := MeasureTheory.tendsto_integral_of_dominated_convergence B
      (fun m => (dyadicWind_integrable_and_shoelace hr f m).1.1) hB_int hdom hpt
    simpa only [enclosedArea, (dyadicWind_integrable_and_shoelace hr f _).2] using this
  refine ⟨hw_int, fun m => ?_⟩
  have hstep : ∀ k : ℕ, |dyadicShoelace r hr f (k + 1) - dyadicShoelace r hr f k| ≤ C * q ^ k := by
    intro k
    rw [← (dyadicWind_integrable_and_shoelace hr f (k + 1)).2,
      ← (dyadicWind_integrable_and_shoelace hr f k).2,
      ← MeasureTheory.integral_sub (dyadicWind_integrable_and_shoelace hr f (k + 1)).1
        (dyadicWind_integrable_and_shoelace hr f k).1]
    exact (MeasureTheory.abs_integral_le_integral_abs).trans (dyadicWind_diff_L1 hr hα hf k)
  have hfin : ∀ K : ℕ, |dyadicShoelace r hr f (m + K) - dyadicShoelace r hr f m| ≤
      C / (1 - q) * q ^ m := by
    intro K
    have htele : dyadicShoelace r hr f (m + K) - dyadicShoelace r hr f m =
        ∑ j ∈ Finset.range K,
          (dyadicShoelace r hr f (m + j + 1) - dyadicShoelace r hr f (m + j)) := by
      induction K with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← ih, Nat.add_assoc, sub_add_sub_cancel']
    rw [htele]
    calc _ ≤ ∑ j ∈ Finset.range K,
            |dyadicShoelace r hr f (m + j + 1) - dyadicShoelace r hr f (m + j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range K, C * q ^ (m + j) := Finset.sum_le_sum fun j _ => hstep (m + j)
      _ = C * q ^ m * ∑ j ∈ Finset.range K, q ^ j := by
          simp_rw [pow_add, ← mul_assoc, ← Finset.mul_sum]
      _ ≤ C * q ^ m * (1 - q)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 (pow_nonneg hq0 m))
          rw [← tsum_geometric_of_lt_one hq0 hq1]
          exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg hq0 j)
            (summable_geometric_of_lt_one hq0 hq1)
      _ = C / (1 - q) * q ^ m := by ring
  have htK : Filter.Tendsto
      (fun K : ℕ => |dyadicShoelace r hr f (m + K) - dyadicShoelace r hr f m|)
      Filter.atTop (nhds |enclosedArea r f - dyadicShoelace r hr f m|) := by
    have hs : Filter.Tendsto (fun K : ℕ => dyadicShoelace r hr f (m + K))
        Filter.atTop (nhds (enclosedArea r f)) :=
      (hS_tend.comp (Filter.tendsto_add_atTop_nat m)).congr fun K => by
        simp only [Function.comp_apply, add_comm]
    exact (hs.sub_const _).abs
  exact le_of_tendsto htK (Filter.Eventually.of_forall hfin)

private lemma holder_winding_integrable {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    MeasureTheory.Integrable (fun z => (windingNumber r f z : ℝ)) MeasureTheory.volume :=
  (holder_dyadic_master hr hα₁ hα₂ hf).1

private lemma holder_winding_abs_integrable {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α)
    (hα₂ : α < 1) {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    MeasureTheory.Integrable (fun z => |(windingNumber r f z : ℝ)|) MeasureTheory.volume :=
  (holder_winding_integrable hr hα₁ hα₂ hf).abs

private lemma enclosedArea_abs_le_unsigned {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α)
    (hα₂ : α < 1) {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    |enclosedArea r f| ≤ unsignedEnclosedArea r f := by
  have _ := holder_winding_integrable hr hα₁ hα₂ hf
  exact MeasureTheory.abs_integral_le_integral_abs

private lemma enclosedArea_uniform_converge {r α : ℝ} (hr : 0 < r)
    (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {fn : ℕ → circleOfRadius r → EuclideanSpace ℝ (Fin 2)}
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)}
    (hfn : ∀ n : ℕ, IsHolderCurve r α (fn n)) (hf : IsHolderCurve r α f)
    (hunif : Filter.Tendsto (fun n : ℕ => sSup (Set.range (fun x => ‖fn n x - f x‖)))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => enclosedArea r (fn n))
      Filter.atTop (nhds (enclosedArea r f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hα : 0 < α := by linarith
  set q : ℝ := (2 : ℝ) ^ (1 - 2 * α)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set K : ℝ := (1 / 2) * (Real.pi * r) ^ (2 * α) / (1 - q)
  have hqt : Filter.Tendsto (fun m : ℕ => K * q ^ m) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 hqt (ε / 3) (by linarith))
  have hKm : K * q ^ m < ε / 3 := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (div_nonneg (by positivity) (sub_nonneg.2 hq1.le)) (pow_nonneg hq0 m))] at this
    exact this
  have hst : Filter.Tendsto (fun n : ℕ => dyadicShoelace r hr (fn n) m)
      Filter.atTop (nhds (dyadicShoelace r hr f m)) := by
    have hbdd : ∀ n : ℕ, BddAbove (Set.range fun x : circleOfRadius r => ‖fn n x - f x‖) := by
      intro n
      have hcn : Continuous fun t : ℝ => ‖fn n (circleMk hr.le t) - f (circleMk hr.le t)‖ :=
        (((holder_continuous hr hα (hfn n)).sub (holder_continuous hr hα hf)).comp
          (circleMk_continuous hr.le)).norm
      obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hcn.continuousOn
      refine ⟨‖fn n (circleMk hr.le tM) - f (circleMk hr.le tM)‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ := circleMk_surjective hr x
      set u := t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ)
      have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
      have hu : u ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨sub_nonneg.2 ((le_div_iff₀' h2p).1 (Int.floor_le _)),
          sub_le_iff_le_add'.2 (by
            linarith [(div_lt_iff₀' h2p).1 (Int.lt_floor_add_one (t / (2 * Real.pi)))])⟩
      have hmk : circleMk hr.le u = circleMk hr.le t := by
        simpa [u, sub_eq_add_neg, mul_comm (2 * Real.pi)] using
          (circleMk_periodic hr.le).int_mul (-⌊t / (2 * Real.pi)⌋) t
      rw [← hmk]; exact htM hu
    have hpt : ∀ j : ℕ, Filter.Tendsto (fun n : ℕ => dyadicVert r hr (fn n) m j)
        Filter.atTop (nhds (dyadicVert r hr f m j)) := by
      intro j
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hunif δ hδ
      refine ⟨N₀, fun n hn => ?_⟩
      rw [dist_eq_norm, dyadicVert, dyadicVert, ← toComplexVec_sub, toComplexVec_norm]
      refine lt_of_le_of_lt (le_csSup (hbdd n) ⟨_, rfl⟩) ?_
      have := hN₀ n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (le_trans (norm_nonneg _) (le_csSup (hbdd n) ⟨circleMk hr.le 0, rfl⟩))]
        at this
    unfold dyadicShoelace
    refine Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => ?_)
    exact Complex.continuous_im.continuousAt.tendsto.comp
      (((Complex.continuous_conj.continuousAt.tendsto.comp (hpt j)).mul (hpt (j + 1))))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hst (ε / 3) (by linarith)
  refine ⟨N₁, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := (holder_dyadic_master hr hα₁ hα₂ (hfn n)).2 m
  have h2 := (holder_dyadic_master hr hα₁ hα₂ hf).2 m
  have h3 : |dyadicShoelace r hr (fn n) m - dyadicShoelace r hr f m| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n hn
  have htri : |enclosedArea r (fn n) - enclosedArea r f| ≤
      |enclosedArea r (fn n) - dyadicShoelace r hr (fn n) m| +
      |dyadicShoelace r hr (fn n) m - dyadicShoelace r hr f m| +
      |enclosedArea r f - dyadicShoelace r hr f m| := by
    have h4 : enclosedArea r (fn n) - enclosedArea r f =
        (enclosedArea r (fn n) - dyadicShoelace r hr (fn n) m) +
        ((dyadicShoelace r hr (fn n) m - dyadicShoelace r hr f m) -
          (enclosedArea r f - dyadicShoelace r hr f m)) := by ring
    rw [h4]
    have habs2 := abs_sub (dyadicShoelace r hr (fn n) m - dyadicShoelace r hr f m)
      (enclosedArea r f - dyadicShoelace r hr f m)
    exact (abs_add_le _ _).trans (by linarith)
  linarith

private lemma c1_loop_enclosedArea {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {F F' : ℝ → ℂ} (hF : ∀ t : ℝ, toComplexVec (f (circleMk hr.le t)) = F t)
    (hF'c : Continuous F') (hFd : ∀ t : ℝ, HasDerivAt F (F' t) t) :
    enclosedArea r f =
      (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (F t) * F' t).im := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hFd t).continuousAt
  set g : ℝ → ℝ := fun t => (starRingEnd ℂ (F t) * F' t).im
  have hgc : Continuous g :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp hFc).mul hF'c)
  have hS_area : Filter.Tendsto (fun m : ℕ => dyadicShoelace r hr f m)
      Filter.atTop (nhds (enclosedArea r f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set q : ℝ := (2 : ℝ) ^ (1 - 2 * α)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    set K : ℝ := (1 / 2) * (Real.pi * r) ^ (2 * α) / (1 - q)
    have ht : Filter.Tendsto (fun m : ℕ => K * q ^ m) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ht ε hε
    refine ⟨M, fun m hm => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt ((holder_dyadic_master hr hα₁ hα₂ hf).2 m) ?_
    have := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (div_nonneg (by positivity) (sub_nonneg.2 hq1.le)) (pow_nonneg hq0 m))] at this
  have hS_int : Filter.Tendsto (fun m : ℕ => dyadicShoelace r hr f m) Filter.atTop
      (nhds ((1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), g t)) := by
    refine (Filter.Tendsto.const_mul (1 / 2) ?_)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 hpi.le) hFc.norm.continuousOn
    set MF : ℝ := ‖F tM‖ + 1
    have hMF : 0 < MF := by linarith [norm_nonneg (F tM)]
    have hFb : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖F t‖ ≤ MF :=
      fun t ht => by linarith [show ‖F t‖ ≤ ‖F tM‖ from htM ht]
    have huc1 := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
        hF'c.continuousOn) (ε / (8 * Real.pi * MF)) (by positivity)
    have huc2 := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
        hgc.continuousOn) (ε / (8 * Real.pi)) (by positivity)
    obtain ⟨δ₁, hδ₁, hF'u⟩ := huc1
    obtain ⟨δ₂, hδ₂, hgu⟩ := huc2
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have ht0 : Filter.Tendsto (fun m : ℕ => 2 * Real.pi / ((2 : ℝ) ^ m))
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)).const_mul (2 * Real.pi)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 ht0 δ hδ
    refine ⟨M, fun m hm => ?_⟩
    set N : ℕ := 2 ^ m
    have hNp : (0 : ℝ) < (N : ℝ) := by positivity
    set h : ℝ := 2 * Real.pi / (N : ℝ)
    have hh0 : 0 < h := by positivity
    have hhδ : h < δ := by
      have := hM m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
        ← Nat.cast_ofNat, ← Nat.cast_pow] at this
    set a : ℕ → ℝ := fun j => 2 * Real.pi * (j : ℝ) / (N : ℝ)
    have ha_step : ∀ j : ℕ, a (j + 1) = a j + h := fun j => by
      simp only [a, h, Nat.cast_add, Nat.cast_one]; ring
    have ha_mem : ∀ j ≤ N, a j ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun j hj => by
      have hjr : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hj
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hNp]; nlinarith [Real.pi_pos]
    have hsum_eq : ∑ j ∈ Finset.range N,
        (starRingEnd ℂ (dyadicVert r hr f m j) * dyadicVert r hr f m (j + 1)).im =
        ∑ j ∈ Finset.range N,
          (starRingEnd ℂ (F (a j)) * (F (a (j + 1)) - F (a j))).im := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dyadicVert, hF, a, mul_sub, Complex.sub_im]
      rw [mul_comm (starRingEnd ℂ (F (a j))) (F (a j)), Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_im, sub_zero]
    have hint_part : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
        ∑ j ∈ Finset.range N, ∫ t in a j..a (j + 1), g t := by
      have hpart : ∀ k : ℕ, (∫ t in (0 : ℝ)..a k, g t) =
          ∑ j ∈ Finset.range k, ∫ t in a j..a (j + 1), g t := by
        intro k
        induction k with
        | zero => simp [a]
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih,
            intervalIntegral.integral_add_adjacent_intervals
              (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
      simpa [a, mul_div_cancel_right₀ _ hNp.ne'] using hpart N
    rw [Real.dist_eq, hsum_eq, hint_part, ← Finset.sum_sub_distrib]
    have hj_bound : ∀ j ∈ Finset.range N,
        |(starRingEnd ℂ (F (a j)) * (F (a (j + 1)) - F (a j))).im -
          ∫ t in a j..a (j + 1), g t| ≤ h * (ε / (4 * Real.pi)) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.1 hj
      have hftc : F (a (j + 1)) - F (a j) = ∫ t in a j..a (j + 1), F' t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFd t)
          (hF'c.intervalIntegrable _ _)).symm
      have hdiff_eq : (starRingEnd ℂ (F (a j)) * (F (a (j + 1)) - F (a j))).im -
          (∫ t in a j..a (j + 1), g t) =
          (∫ t in a j..a (j + 1),
            ((starRingEnd ℂ (F (a j)) * (F' t - F' (a j))).im + (g (a j) - g t))) := by
        have h1 : (starRingEnd ℂ (F (a j)) * (F (a (j + 1)) - F (a j))).im =
            ∫ t in a j..a (j + 1), (starRingEnd ℂ (F (a j)) * F' t).im := by
          rw [hftc, ← intervalIntegral.integral_const_mul]
          exact (Complex.imCLM.intervalIntegral_comp_comm
            ((hF'c.const_mul _).intervalIntegrable _ _)).symm
        rw [h1, ← intervalIntegral.integral_sub
          (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
          (hgc.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [g, mul_sub, Complex.sub_im]; ring
      rw [hdiff_eq]
      have haj_le : a j ≤ a (j + 1) := by rw [ha_step]; linarith
      refine (intervalIntegral.abs_integral_le_integral_abs haj_le).trans ?_
      have hpt_le : ∀ t ∈ Set.Icc (a j) (a (j + 1)),
          |(starRingEnd ℂ (F (a j)) * (F' t - F' (a j))).im + (g (a j) - g t)| ≤
            ε / (4 * Real.pi) := by
        intro t ht
        have htI : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨(ha_mem j hjN.le).1.trans ht.1, ht.2.trans (ha_mem (j + 1) hjN).2⟩
        have hdt : dist t (a j) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
          linarith [ht.2, ha_step j]
        have he1 : ‖F' t - F' (a j)‖ < ε / (8 * Real.pi * MF) := by
          simpa [dist_eq_norm] using
            hF'u t htI (a j) (ha_mem j hjN.le) (lt_of_lt_of_le hdt (min_le_left _ _))
        have he2 : |g (a j) - g t| < ε / (8 * Real.pi) := by
          simpa [Real.dist_eq, abs_sub_comm] using
            hgu t htI (a j) (ha_mem j hjN.le) (lt_of_lt_of_le hdt (min_le_right _ _))
        have he1' : |(starRingEnd ℂ (F (a j)) * (F' t - F' (a j))).im| ≤ ε / (8 * Real.pi) := by
          calc _ ≤ ‖F (a j)‖ * ‖F' t - F' (a j)‖ :=
                (Complex.abs_im_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
            _ ≤ MF * (ε / (8 * Real.pi * MF)) :=
                mul_le_mul (hFb (a j) (ha_mem j hjN.le)) he1.le (norm_nonneg _) hMF.le
            _ = ε / (8 * Real.pi) := by field_simp
        have hsum2 : |(starRingEnd ℂ (F (a j)) * (F' t - F' (a j))).im| + |g (a j) - g t| ≤
            ε / (4 * Real.pi) := by
          have : ε / (8 * Real.pi) + ε / (8 * Real.pi) = ε / (4 * Real.pi) := by ring
          linarith
        exact (abs_add_le _ _).trans hsum2
      calc _ ≤ ∫ _ in a j..a (j + 1), (ε / (4 * Real.pi)) :=
            intervalIntegral.integral_mono_on haj_le
              (((Complex.continuous_im.comp ((hF'c.sub continuous_const).const_mul _)).add
                (continuous_const.sub hgc)).abs.intervalIntegrable _ _)
              intervalIntegrable_const hpt_le
        _ = h * (ε / (4 * Real.pi)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, ha_step, add_sub_cancel_left]
    have htot : |∑ j ∈ Finset.range N,
        ((starRingEnd ℂ (F (a j)) * (F (a (j + 1)) - F (a j))).im -
          ∫ t in a j..a (j + 1), g t)| ≤ ε / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj_bound).trans_eq ?_)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h]
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
      field_simp [hNp.ne', hpi]; ring
    linarith
  exact tendsto_nhds_unique hS_area hS_int

private lemma loopFourierCoeff_eq {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    loopFourierCoeff r f k =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          toComplexVec (f (circleMk hr.le t)) *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
  unfold loopFourierCoeff
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hex : ∃ x : circleOfRadius r, x.1 = planeVec (r * Real.cos t) (r * Real.sin t) :=
    ⟨circleMk hr.le t, rfl⟩
  rw [dif_pos hex]
  have hch : Classical.choose hex = circleMk hr.le t := Subtype.ext (Classical.choose_spec hex)
  rw [hch, toComplexVec]

private lemma fourierCoeffOn_two_pi {G : ℝ → ℂ} (k : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) G k =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          G t * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul, fourier_coe_apply, mul_comm]
  congr 2
  push_cast
  field_simp [h2pi]

private lemma holder_fourier_shift_hasSum {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) (h : ℝ) :
    HasSum (fun k : ℤ => 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2)
      ((2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2) := by
  set F : ℝ → ℂ := fun t => toComplexVec (f (circleMk hr.le t))
  have htc : Continuous toComplexVec := toComplexVec_continuous
  have hFc : Continuous F :=
    htc.comp ((holder_continuous hr hα hf).comp (circleMk_continuous hr.le))
  have hFper : Function.Periodic F (2 * Real.pi) := fun t => by
    simp only [F, circleMk_periodic hr.le t]
  set G : ℝ → ℂ := fun t => F (t + h) - F t
  have hGc : Continuous G := (hFc.comp (continuous_id.add continuous_const)).sub hFc
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hL2 : MeasureTheory.MemLp G 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 h2pi.le)
      hGc.norm.continuousOn
    exact MeasureTheory.MemLp.of_bound hGc.aestronglyMeasurable.restrict ‖G tM‖
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        htM ⟨ht.1.le, ht.2⟩)
  have hpars := hasSum_sq_fourierCoeffOn h2pi hL2
  have hcoeff : ∀ k : ℤ, fourierCoeffOn h2pi G k =
      (Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) - 1) * loopFourierCoeff r f k := by
    intro k
    rw [fourierCoeffOn_two_pi, loopFourierCoeff_eq hr f k]
    have hshift : (∫ t in (0 : ℝ)..(2 * Real.pi),
        F (t + h) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            F t * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
      have h1 : ∀ t : ℝ, F (t + h) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) *
            (F (t + h) * Complex.exp (-Complex.I * (k : ℂ) * ((t + h : ℝ) : ℂ))) := fun t => by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [h1, intervalIntegral.integral_const_mul]
      congr 1
      have hper_int : Function.Periodic
          (fun u : ℝ => F u * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))) (2 * Real.pi) := by
        intro u
        simp only [hFper u, Complex.ofReal_add]
        have hexp : -Complex.I * (k : ℂ) * ((u : ℂ) + ((2 * Real.pi : ℝ) : ℂ)) =
            -Complex.I * (k : ℂ) * (u : ℂ) + ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [intervalIntegral.integral_comp_add_right
        (fun u : ℝ => F u * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))) h]
      simpa only [zero_add, add_comm h (2 * Real.pi)] using hper_int.intervalIntegral_add_eq h 0
    have hint1 : IntervalIntegrable
        (fun t : ℝ => F (t + h) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hFc.comp (continuous_id.add continuous_const)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun t : ℝ => F t * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hFc.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    simp only [G, sub_mul]
    rw [intervalIntegral.integral_sub hint1 hint2, hshift]
    ring
  have hnorm_exp : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    intro θ
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, mul_one, zero_add, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin]
    linear_combination 4 * Real.sin (θ / 2) ^ 2 * hsc
  have hterm : ∀ k : ℤ, ‖fourierCoeffOn h2pi G k‖ ^ 2 =
      4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 := by
    intro k
    rw [hcoeff k, norm_mul, mul_pow,
      show Complex.I * (k : ℂ) * (h : ℂ) = Complex.I * (((k : ℝ) * h : ℝ) : ℂ) by
        push_cast; ring,
      hnorm_exp]
  have hrhs : (2 * Real.pi - 0)⁻¹ • (∫ t in (0 : ℝ)..(2 * Real.pi), ‖G t‖ ^ 2) =
      (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2 := by
    rw [sub_zero, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [G, F, ← toComplexVec_sub, toComplexVec_norm]
  simpa only [hterm, hrhs] using hpars

private lemma holder_fourier_dyadic_bound {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (_hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) (m : ℕ) :
    (∑ k ∈ (Finset.Icc (-(2 ^ (m + 1) : ℤ)) (2 ^ (m + 1) : ℤ)).filter
        (fun k : ℤ => (2 ^ m : ℤ) ≤ |k| ∧ |k| < (2 ^ (m + 1) : ℤ)),
        |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) ≤
      (Real.pi * r / 2) ^ (2 * α) * ((2 : ℝ) ^ (1 - 2 * α)) ^ m := by
  have hα : 0 < α := by linarith
  set h : ℝ := Real.pi / ((2 ^ (m + 1) : ℕ) : ℝ)
  have hh0 : 0 < h := by positivity
  have hhpi : h ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast Nat.one_le_two_pow)
  have hsum := holder_fourier_shift_hasSum hr hα hf h
  set S := (Finset.Icc (-(2 ^ (m + 1) : ℤ)) (2 ^ (m + 1) : ℤ)).filter
    (fun k : ℤ => (2 ^ m : ℤ) ≤ |k| ∧ |k| < (2 ^ (m + 1) : ℤ))
  have hshift_le : (2 * Real.pi)⁻¹ *
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2) ≤
      (r * h) ^ (2 * α) := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2 ≤ ((r * h) ^ α) ^ 2 := by
      intro t _
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((isHolderCurve_iff_shift hr hα f).1 hf t h ⟨hh0, hhpi⟩) 2
    have hcont : Continuous fun t : ℝ =>
        ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2 :=
      ((((holder_continuous hr hα hf).comp
          ((circleMk_continuous hr.le).comp (continuous_id.add continuous_const))).sub
        ((holder_continuous hr hα hf).comp (circleMk_continuous hr.le))).norm).pow 2
    have hint_le : (∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2) ≤
        2 * Real.pi * ((r * h) ^ α) ^ 2 := by
      calc _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), ((r * h) ^ α) ^ 2 :=
            intervalIntegral.integral_mono_on (by positivity)
              (hcont.intervalIntegrable _ _) intervalIntegrable_const hpt
        _ = 2 * Real.pi * ((r * h) ^ α) ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ((r * h) ^ α) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((r * h) ^ α) ^ 2 := inv_mul_cancel_left₀ (by positivity) _
      _ = (r * h) ^ (2 * α) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  have hfin_le : (∑ k ∈ S, 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2) ≤
      (r * h) ^ (2 * α) :=
    (hsum.summable.sum_le_tsum S (fun k _ => by positivity)).trans
      (by rwa [hsum.tsum_eq])
  have hsin_lb : ∀ k ∈ S, 2 ≤ 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have hk1 : ((2 : ℝ) ^ m) ≤ |(k : ℝ)| := by exact_mod_cast hk'.1
    have hk2 : |(k : ℝ)| ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hk'.2.le
    set θ : ℝ := |(k : ℝ)| * h / 2
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hθ1 : Real.pi / 4 ≤ θ := by
      simp only [θ, h, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc Real.pi / 4 = (2 : ℝ) ^ m * (Real.pi / ((2 : ℝ) ^ m * 2)) / 2 := by
            field_simp [h2m.ne']; ring
        _ ≤ |(k : ℝ)| * (Real.pi / ((2 : ℝ) ^ m * 2)) / 2 := by gcongr
    have hθ2 : θ ≤ Real.pi / 2 := by
      simp only [θ, h, Nat.cast_pow, Nat.cast_ofNat]
      have : |(k : ℝ)| * (Real.pi / (2 : ℝ) ^ (m + 1)) / 2 ≤
          (2 : ℝ) ^ (m + 1) * (Real.pi / (2 : ℝ) ^ (m + 1)) / 2 := by gcongr
      refine this.trans_eq ?_
      have h2m1 : ((2 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
      field_simp [h2m1]
    have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ2 hθ1
    have hsq_eq : Real.sin ((k : ℝ) * h / 2) ^ 2 = Real.sin θ ^ 2 := by
      have : |((k : ℝ) * h / 2)| = θ := by
        simp only [θ, abs_div, abs_mul, abs_of_pos hh0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [← this]
      rcases abs_cases ((k : ℝ) * h / 2) with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha]
      · rw [ha, Real.sin_neg, neg_sq]
    rw [Real.sin_pi_div_four] at hsin_ge
    rw [hsq_eq]
    have hsq_ge : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin θ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 2
    have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hshell : (∑ k ∈ S, |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) ≤
      (2 : ℝ) ^ m * (r * h) ^ (2 * α) := by
    calc _ ≤ ∑ k ∈ S, (2 : ℝ) ^ (m + 1) * ‖loopFourierCoeff r f k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : |(k : ℝ)| ≤ (2 : ℝ) ^ (m + 1) := by
            exact_mod_cast (Finset.mem_filter.1 hk).2.2.le
          exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
      _ = (2 : ℝ) ^ m * ∑ k ∈ S, 2 * ‖loopFourierCoeff r f k‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (2 : ℝ) ^ m *
            ∑ k ∈ S, 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right (hsin_lb k hk) (sq_nonneg _)) (by positivity)
      _ ≤ (2 : ℝ) ^ m * (r * h) ^ (2 * α) :=
          mul_le_mul_of_nonneg_left hfin_le (by positivity)
  refine hshell.trans_eq ?_
  have hrh : (r * h) ^ (2 * α) =
      (Real.pi * r / 2) ^ (2 * α) * ((2 : ℝ) ^ (-(2 * α))) ^ m := by
    rw [show r * h = (Real.pi * r / 2) / ((2 : ℝ) ^ m) by
      simp only [h, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring,
      Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m),
      ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (m : ℝ) (-(2 * α)), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
  have hbase : (2 : ℝ) * (2 : ℝ) ^ (-(2 * α)) = (2 : ℝ) ^ (1 - 2 * α) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (-(2 * α)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * α)) by
      rw [Real.rpow_one], ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sub_eq_add_neg]
  rw [hrh, ← mul_assoc, mul_comm ((2 : ℝ) ^ m), mul_assoc, ← mul_pow, hbase]

private lemma holder_fourier_tsum_le {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    Summable (fun k : ℤ => |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) ∧
      (∑' k : ℤ, |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) ≤
        (Real.pi * r / 2) ^ (2 * α) / (1 - (2 : ℝ) ^ (1 - 2 * α)) := by
  set q : ℝ := (2 : ℝ) ^ (1 - 2 * α)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C : ℝ := (Real.pi * r / 2) ^ (2 * α)
  set a : ℤ → ℝ := fun k => |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2
  have ha_nn : ∀ k : ℤ, 0 ≤ a k := fun k => by positivity
  have hfin : ∀ F : Finset ℤ, ∑ k ∈ F, a k ≤ C / (1 - q) := by
    intro F
    set M : ℕ := F.sup Int.natAbs + 1
    have hM : F.sup Int.natAbs < M := Nat.lt_succ_self _
    have hsub : ∑ k ∈ F, a k ≤ ∑ m ∈ Finset.range M,
        ∑ k ∈ (Finset.Icc (-(2 ^ (m + 1) : ℤ)) (2 ^ (m + 1) : ℤ)).filter
          (fun k : ℤ => (2 ^ m : ℤ) ≤ |k| ∧ |k| < (2 ^ (m + 1) : ℤ)), a k := by
      rw [← Finset.sum_biUnion]
      · have h0 : a 0 = 0 := by simp [a]
        calc ∑ k ∈ F, a k = ∑ k ∈ F.erase 0, a k := by
              by_cases h0F : (0 : ℤ) ∈ F
              · rw [← Finset.add_sum_erase F a h0F, h0, zero_add]
              · rw [Finset.erase_eq_of_notMem h0F]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => ha_nn k)
        have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
        have hkF : k ∈ F := (Finset.mem_erase.1 hk).2
        have hkp : 0 < k.natAbs := Int.natAbs_pos.2 hk0
        set m : ℕ := Nat.log 2 k.natAbs
        have hm1 : 2 ^ m ≤ k.natAbs := Nat.pow_log_le_self 2 hkp.ne'
        have hm2 : k.natAbs < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k.natAbs
        have hmM : m < M := by
          have hle1 : m < k.natAbs := lt_of_lt_of_le Nat.lt_two_pow_self hm1
          have hle2 : k.natAbs ≤ F.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hkF
          have hle3 : k.natAbs < M := lt_of_le_of_lt hle2 hM
          exact lt_trans hle1 hle3
        have habs : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
        refine Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hmM, Finset.mem_filter.2 ⟨?_, ?_, ?_⟩⟩
        · rw [Finset.mem_Icc]
          have : |k| ≤ (2 ^ (m + 1) : ℤ) := by rw [habs]; exact_mod_cast hm2.le
          exact abs_le.1 this
        · rw [habs]; exact_mod_cast hm1
        · rw [habs]; exact_mod_cast hm2
      · intro m₁ _ m₂ _ hne
        refine Finset.disjoint_left.2 fun k hk₁ hk₂ => ?_
        have h₁ := (Finset.mem_filter.1 hk₁).2
        have h₂ := (Finset.mem_filter.1 hk₂).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (2 ^ (m₁ + 1) : ℤ) ≤ (2 ^ m₂ : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt
          linarith
        · have : (2 ^ (m₂ + 1) : ℤ) ≤ (2 ^ m₁ : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hgt
          linarith
    refine hsub.trans ?_
    calc _ ≤ ∑ m ∈ Finset.range M, C * q ^ m :=
          Finset.sum_le_sum fun m _ => holder_fourier_dyadic_bound hr hα₁ hα₂ hf m
      _ = C * ∑ m ∈ Finset.range M, q ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (1 - q)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← tsum_geometric_of_lt_one hq0 hq1]
          exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun m _ => pow_nonneg hq0 m
      _ = C / (1 - q) := by ring
  have hsum : Summable a := summable_of_sum_le ha_nn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

private lemma holder_fourier_summable {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    Summable (fun k : ℤ => |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) :=
  (holder_fourier_tsum_le hr hα₁ hα₂ hf).1

private lemma exp_int_integral (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, intervalIntegral.integral_const, Complex.real_smul]
  · rw [if_neg hk]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hk)
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ))
          (Complex.I * (k : ℂ)) t := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (Complex.I * (k : ℂ))
      have h2 := (h1.cexp).const_mul (Complex.I * (k : ℂ))⁻¹
      rwa [mul_comm (Complex.exp _), inv_mul_cancel_left₀ hc] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h2pi]; simp

private noncomputable def fejerKer (N : ℕ) (u : ℝ) : ℝ :=
  ((N : ℝ) + 1)⁻¹ *
    ‖∑ m ∈ Finset.range (N + 1), Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))‖ ^ 2

private lemma fejerKer_fourier (N : ℕ) (u : ℝ) :
    ((fejerKer N u : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((1 - |(k : ℝ)| / ((N : ℝ) + 1) : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) := by
  have hNp : ((N : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (N : ℝ) + 1 ≠ 0)
  rw [fejerKer, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  have hconj : ∀ a b : ℕ,
      Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (b : ℂ) * (u : ℂ))) =
      Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (u : ℂ)) := by
    intro a b
    rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_natCast,
      Complex.conj_ofReal, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hconj]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1))
    (t := Finset.Icc (-(N : ℤ)) (N : ℤ))
    (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
    (fun p hp => by
      have h1 : p.1 < N + 1 := (Finset.mem_product.1 hp).1 |> Finset.mem_range.1
      have h2 : p.2 < N + 1 := (Finset.mem_product.1 hp).2 |> Finset.mem_range.1
      rw [Finset.mem_Icc]; omega)
    (fun p : ℕ × ℕ => Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (u : ℂ)))
  have hpr : (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (u : ℂ))) = _ :=
    (Finset.sum_product' (Finset.range (N + 1)) (Finset.range (N + 1))
      (fun a b => Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (u : ℂ)))).symm.trans
      hfib.symm
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (congrArg (((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ·) hpr).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hconst : ∀ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k),
      Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) :=
    fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hkI := Finset.mem_Icc.1 hk
  have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = N + 1 - k.natAbs := by
    have hkN : k.natAbs ≤ N := by omega
    rw [← Finset.card_range (N + 1 - k.natAbs)]
    rcases le_or_gt 0 k with hk0 | hkn
    · have hke : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hk0).symm
      refine Finset.card_bij (fun p _ => p.2)
        (fun p hp => by
          have hpf := Finset.mem_filter.1 hp
          have h1 := Finset.mem_range.1 (Finset.mem_product.1 hpf.1).1
          rw [Finset.mem_range]; omega)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have f₁ := (Finset.mem_filter.1 hp₁).2
          have f₂ := (Finset.mem_filter.1 hp₂).2
          ext <;> omega)
        (fun b hb => ⟨(b + k.natAbs, b), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 hb; omega),
            Finset.mem_range.2 (by have := Finset.mem_range.1 hb; omega)⟩, by omega⟩, rfl⟩)
    · have hke : k = -(k.natAbs : ℤ) := by omega
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => by
          have hpf := Finset.mem_filter.1 hp
          have h2 := Finset.mem_range.1 (Finset.mem_product.1 hpf.1).2
          rw [Finset.mem_range]; omega)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have f₁ := (Finset.mem_filter.1 hp₁).2
          have f₂ := (Finset.mem_filter.1 hp₂).2
          ext <;> omega)
        (fun a ha => ⟨(a, a + k.natAbs), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 ha; omega),
            Finset.mem_range.2 (by have := Finset.mem_range.1 ha; omega)⟩, by omega⟩, rfl⟩)
  rw [hcard]
  have hkN : k.natAbs ≤ N + 1 := by omega
  have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rcases Int.natAbs_eq k with h | h <;> rw [h] <;> simp
  rw [Nat.cast_sub hkN, habs, Complex.ofReal_inv]
  push_cast
  field_simp [hNp]

private lemma fejerKer_nonneg (N : ℕ) (u : ℝ) : 0 ≤ fejerKer N u := by
  unfold fejerKer; positivity

private lemma fejerKer_continuous (N : ℕ) : Continuous (fejerKer N) :=
  continuous_const.mul ((continuous_finsetSum _ fun _ _ =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).norm.pow 2)

private lemma fejerKer_integral (N : ℕ) :
    (2 * Real.pi)⁻¹ * (∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u) = 1 := by
  have hc : (∫ u in (0 : ℝ)..(2 * Real.pi), ((fejerKer N u : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    simp_rw [fejerKer_fourier]
    rw [intervalIntegral.integral_finsetSum fun k _ => by
      refine Continuous.intervalIntegrable ?_ _ _; fun_prop]
    simp_rw [intervalIntegral.integral_const_mul, exp_int_integral, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' _ 0]
    simp
  have hr : (∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u) = 2 * Real.pi := by
    have := congrArg Complex.re hc
    rwa [intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.ofReal_re] at this
  rw [hr, inv_mul_cancel₀ (by positivity)]

private lemma fejerKer_tail_le (N : ℕ) {δ u : ℝ} (hδ : 0 < δ)
    (hu : u ∈ Set.Icc δ (2 * Real.pi - δ)) :
    fejerKer N u ≤ (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹ := by
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos, hu.1, hu.2])
  have hsin_le : Real.sin (δ / 2) ≤ Real.sin (u / 2) := by
    rcases le_or_gt u Real.pi with hle | hgt
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith [hu.1])
    · rw [← Real.sin_pi_sub (u / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith [hu.2])
  set z : ℂ := Complex.exp (Complex.I * (u : ℂ))
  have hgeom : (∑ m ∈ Finset.range (N + 1), Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) *
      (z - 1) = z ^ (N + 1) - 1 := by
    have hpow : ∀ m : ℕ, Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) = z ^ m := fun m => by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    exact geom_sum_mul z (N + 1)
  have hzn : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
    have hz1 : ‖z‖ = 1 := by
      simp [z, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    calc ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  have hzsub : ‖z - 1‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := by
    rw [show z = Complex.exp ((u : ℂ) * Complex.I) by simp [z, mul_comm],
      Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, mul_one, zero_add, Complex.one_im, sub_zero]
    have hc : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (u / 2)
      have h2 := Real.sin_sq_add_cos_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h1; linarith
    have hs : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      simpa [show 2 * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)
    rw [hc, hs]
    linear_combination 4 * Real.sin (u / 2) ^ 2 * Real.sin_sq_add_cos_sq (u / 2)
  have hprod : ‖∑ m ∈ Finset.range (N + 1), Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))‖ ^ 2 *
      (4 * Real.sin (δ / 2) ^ 2) ≤ 4 := by
    calc _ ≤ ‖∑ m ∈ Finset.range (N + 1), Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))‖ ^ 2 *
            ‖z - 1‖ ^ 2 := by
          rw [hzsub]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_pos.le hsin_le 2) (by norm_num))
            (sq_nonneg _)
      _ = ‖z ^ (N + 1) - 1‖ ^ 2 := by rw [← mul_pow, ← norm_mul, hgeom]
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
      _ = 4 := by norm_num
  have hsq_le : ‖∑ m ∈ Finset.range (N + 1), Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))‖ ^ 2 ≤
      (Real.sin (δ / 2) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (sq_pos_of_pos hsin_pos)]
    linarith
  rw [fejerKer, mul_inv]
  exact mul_le_mul_of_nonneg_left hsq_le (by positivity)

private lemma holder_parseval_green {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    enclosedArea r f =
      Real.pi * ∑' k : ℤ, (k : ℝ) * ‖loopFourierCoeff r f k‖ ^ 2 := by
  have hα : 0 < α := by linarith
  set F : ℝ → ℂ := fun t => toComplexVec (f (circleMk hr.le t))
  have htc : Continuous toComplexVec := toComplexVec_continuous
  have hFc : Continuous F :=
    htc.comp ((holder_continuous hr hα hf).comp (circleMk_continuous hr.le))
  have hFper : Function.Periodic F (2 * Real.pi) := fun t => by
    simp only [F, circleMk_periodic hr.le t]
  set c : ℤ → ℂ := loopFourierCoeff r f
  set w : ℕ → ℤ → ℝ := fun N k => 1 - |(k : ℝ)| / ((N : ℝ) + 1)
  set P : ℕ → ℝ → ℂ := fun N t =>
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((w N k : ℝ) : ℂ) * c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  set P' : ℕ → ℝ → ℂ := fun N t =>
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((w N k : ℝ) : ℂ) * c k * (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hP_conv : ∀ (N : ℕ) (t : ℝ), P N t =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ u in (0 : ℝ)..(2 * Real.pi), ((fejerKer N u : ℝ) : ℂ) * F (t - u) := by
    intro N t
    simp_rw [fejerKer_fourier, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ => by
      refine Continuous.intervalIntegrable ?_ _ _; fun_prop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ u : ℝ,
        ((w N k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) * F (t - u) =
        ((w N k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
          (F (t - u) * Complex.exp (-Complex.I * (k : ℂ) * ((t - u : ℝ) : ℂ))) := fun u => by
      rw [mul_assoc ((w N k : ℝ) : ℂ), mul_assoc ((w N k : ℝ) : ℂ)]
      congr 1
      rw [mul_comm (F (t - u)), ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [w] at hterm
    simp_rw [hterm, intervalIntegral.integral_const_mul]
    have hsub_int : (∫ u in (0 : ℝ)..(2 * Real.pi),
        F (t - u) * Complex.exp (-Complex.I * (k : ℂ) * ((t - u : ℝ) : ℂ))) =
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          F s * Complex.exp (-Complex.I * (k : ℂ) * (s : ℂ)) := by
      set g : ℝ → ℂ := fun s => F s * Complex.exp (-Complex.I * (k : ℂ) * (s : ℂ))
      have hgper : Function.Periodic g (2 * Real.pi) := fun s => by
        simp only [g, hFper s, Complex.ofReal_add]
        rw [show -Complex.I * (k : ℂ) * ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ)) =
          -Complex.I * (k : ℂ) * (s : ℂ) + ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [intervalIntegral.integral_comp_sub_left g t]
      simpa [show t - 2 * Real.pi + 2 * Real.pi = t by ring, sub_zero] using
        hgper.intervalIntegral_add_eq (t - 2 * Real.pi) 0
    rw [hsub_int]
    simp only [c, loopFourierCoeff_eq hr f k, F]
    ring
  have hPper : ∀ N : ℕ, Function.Periodic (P N) (2 * Real.pi) := fun N t => by
    simp only [P, Complex.ofReal_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show Complex.I * (k : ℂ) * ((t : ℂ) + ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (k : ℂ) * (t : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set fn : ℕ → circleOfRadius r → EuclideanSpace ℝ (Fin 2) :=
    fun N => complexLoopToCircle r (P N)
  have hfn_hold : ∀ N : ℕ, IsHolderCurve r α (fn N) := by
    intro N
    rw [isHolderCurve_iff_shift hr hα]
    intro t h hh
    rw [← toComplexVec_norm, toComplexVec_sub,
      complexLoopToCircle_circleMk hr (hPper N) (t + h),
      complexLoopToCircle_circleMk hr (hPper N) t, hP_conv, hP_conv, ← mul_sub,
      ← intervalIntegral.integral_sub
        (f := fun u : ℝ => ((fejerKer N u : ℝ) : ℂ) * F (t + h - u))
        (g := fun u : ℝ => ((fejerKer N u : ℝ) : ℂ) * F (t - u))
        (by have := fejerKer_continuous N; refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
        (by have := fejerKer_continuous N; refine Continuous.intervalIntegrable ?_ _ _; fun_prop),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : ‖∫ u in (0 : ℝ)..(2 * Real.pi),
        (((fejerKer N u : ℝ) : ℂ) * F (t + h - u) -
          ((fejerKer N u : ℝ) : ℂ) * F (t - u))‖ ≤
        ∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u * (r * h) ^ α := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
      have hfcN := fejerKer_continuous N
      refine intervalIntegral.integral_mono_on (by positivity)
        (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
        (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop) fun u _ => ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKer_nonneg N u)]
      refine mul_le_mul_of_nonneg_left ?_ (fejerKer_nonneg N u)
      simp only [F, show t + h - u = (t - u) + h by ring, ← toComplexVec_sub, toComplexVec_norm]
      exact (isHolderCurve_iff_shift hr hα f).1 hf (t - u) h hh
    calc _ ≤ (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u * (r * h) ^ α :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u) * (r * h) ^ α := by
          rw [intervalIntegral.integral_mul_const, mul_assoc]
      _ = (r * h) ^ α := by rw [fejerKer_integral N, one_mul]
  have hunif : Filter.Tendsto (fun N : ℕ => sSup (Set.range fun x => ‖fn N x - f x‖))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' : ℝ := ε / 3
    have hε' : 0 < ε' := by positivity
    set δ : ℝ := min (Real.pi / 2) ((ε' ^ (1 / α)) / r)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδpi : δ ≤ Real.pi / 2 := min_le_left _ _
    have hhold_δ : ∀ (t u : ℝ), |u| ≤ δ → ‖F (t - u) - F t‖ ≤ ε' := by
      intro t u hu
      simp only [F, ← toComplexVec_sub, toComplexVec_norm]
      have h1 : ‖f (circleMk hr.le (t - u)) - f (circleMk hr.le t)‖ ≤ (r * δ) ^ α := by
        refine (hf _ _).trans ?_
        rw [circlePathDist_circleMk hr]
        exact Real.rpow_le_rpow (mul_nonneg hr.le (arcDist_nonneg _ _))
          (mul_le_mul_of_nonneg_left ((arcDist_le_abs _ _).trans (by simpa using hu)) hr.le) hα.le
      refine h1.trans ?_
      have hrd : r * δ ≤ ε' ^ (1 / α) := by
        calc r * δ ≤ r * (ε' ^ (1 / α) / r) := mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
          _ = ε' ^ (1 / α) := mul_div_cancel₀ _ hr.ne'
      calc (r * δ) ^ α ≤ (ε' ^ (1 / α)) ^ α := Real.rpow_le_rpow (by positivity) hrd hα.le
        _ = ε' := by
            rw [← Real.rpow_mul hε'.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hdiam : ∀ t u : ℝ, ‖F (t - u) - F t‖ ≤ (Real.pi * r) ^ α := fun t u => by
      simp only [F, ← toComplexVec_sub, toComplexVec_norm]
      exact (hf _ _).trans (Real.rpow_le_rpow (circlePathDist_nonneg hr.le _ _)
        (circlePathDist_le_pi_mul hr.le _ _) hα.le)
    have hsin_pos : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have htail_t : Filter.Tendsto
        (fun N : ℕ => (Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 := h1.const_mul ((Real.pi * r) ^ α * (Real.sin (δ / 2) ^ 2)⁻¹)
      rw [mul_zero] at h2
      exact h2.congr fun N => by
        rw [mul_inv]; ring
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htail_t ε' hε'
    refine ⟨N₀, fun N hN => ?_⟩
    have hpt_bound : ∀ x : circleOfRadius r, ‖fn N x - f x‖ ≤ 2 * ε' := by
      intro x
      obtain ⟨t, rfl⟩ := circleMk_surjective hr x
      rw [← toComplexVec_norm, toComplexVec_sub, complexLoopToCircle_circleMk hr (hPper N) t]
      have hFt : F t = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ u in (0 : ℝ)..(2 * Real.pi), ((fejerKer N u : ℝ) : ℂ) * F t := by
        rw [intervalIntegral.integral_mul_const, ← mul_assoc,
          intervalIntegral.integral_ofReal]
        have hfi : (∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u) = 2 * Real.pi := by
          have h1 := congrArg ((2 * Real.pi) * ·) (fejerKer_integral N)
          rwa [mul_inv_cancel_left₀ (by positivity), mul_one] at h1
        rw [hfi, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)), one_mul]
      change ‖P N t - F t‖ ≤ 2 * ε'
      conv_lhs => rw [hP_conv N t, hFt]
      have hfcN := fejerKer_continuous N
      rw [← mul_sub, ← intervalIntegral.integral_sub
        (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
        (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop),
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ‖((fejerKer N u : ℝ) : ℂ) * F (t - u) - ((fejerKer N u : ℝ) : ℂ) * F t‖ ≤
            fejerKer N u * ε' +
              (Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹ := by
        intro u hu
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKer_nonneg N u)]
        by_cases hmid : u ∈ Set.Icc δ (2 * Real.pi - δ)
        · have : fejerKer N u * ‖F (t - u) - F t‖ ≤
              (Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹ := by
            rw [mul_comm ((Real.pi * r) ^ α)]
            exact mul_le_mul (fejerKer_tail_le N hδ hmid) (hdiam t u)
              (norm_nonneg _) (by positivity)
          linarith [mul_nonneg (fejerKer_nonneg N u) hε'.le]
        · have hnear : ‖F (t - u) - F t‖ ≤ ε' := by
            rcases lt_or_ge u δ with hlt | hge
            · exact hhold_δ t u (by rw [abs_of_nonneg hu.1]; exact hlt.le)
            · have hgt : 2 * Real.pi - δ < u := lt_of_not_ge fun hle => hmid ⟨hge, hle⟩
              have hper' : F (t - u) = F (t - (u - 2 * Real.pi)) := by
                rw [show t - (u - 2 * Real.pi) = (t - u) + 2 * Real.pi by ring, hFper]
              rw [hper']
              exact hhold_δ t (u - 2 * Real.pi) (abs_le.2 ⟨by linarith, by linarith [hu.2]⟩)
          have : fejerKer N u * ‖F (t - u) - F t‖ ≤ fejerKer N u * ε' :=
            mul_le_mul_of_nonneg_left hnear (fejerKer_nonneg N u)
          have hpos2 : 0 ≤ (Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹ := by
            positivity
          linarith
      have hint_b : ‖∫ u in (0 : ℝ)..(2 * Real.pi),
          (((fejerKer N u : ℝ) : ℂ) * F (t - u) - ((fejerKer N u : ℝ) : ℂ) * F t)‖ ≤
          (∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u) * ε' +
            2 * Real.pi * ((Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹) := by
        refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
        refine (intervalIntegral.integral_mono_on (by positivity)
          (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
          (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop) hpoint).trans_eq ?_
        rw [intervalIntegral.integral_add
          (f := fun u : ℝ => fejerKer N u * ε')
          (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
          intervalIntegrable_const, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hN' : (Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹ < ε' := by
        have := hN₀ N hN
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      calc _ ≤ (2 * Real.pi)⁻¹ * ((∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u) * ε' +
              2 * Real.pi * ((Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left hint_b (by positivity)
        _ = ((2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), fejerKer N u) * ε' +
              (Real.pi * r) ^ α * (((N : ℝ) + 1) * Real.sin (δ / 2) ^ 2)⁻¹ := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel_left₀ (by positivity)]
        _ ≤ 2 * ε' := by rw [fejerKer_integral N, one_mul]; linarith
    have hsup_le : sSup (Set.range fun x : circleOfRadius r => ‖fn N x - f x‖) ≤ 2 * ε' :=
      csSup_le ⟨_, ⟨circleMk hr.le 0, rfl⟩⟩ fun _ ⟨x, hx⟩ => hx ▸ hpt_bound x
    have hsup_nn : 0 ≤ sSup (Set.range fun x : circleOfRadius r => ‖fn N x - f x‖) :=
      le_trans (norm_nonneg _)
        (le_csSup ⟨2 * ε', fun _ ⟨x, hx⟩ => hx ▸ hpt_bound x⟩ ⟨circleMk hr.le 0, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
    have h2e : 2 * ε' < ε := by simp only [ε']; linarith
    linarith
  have hA_fn : ∀ N : ℕ, enclosedArea r (fn N) =
      Real.pi * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (k : ℝ) * (w N k ^ 2 * ‖c k‖ ^ 2) := by
    intro N
    have hPd : ∀ t : ℝ, HasDerivAt (P N) (P' N t) t := fun t => by
      simpa only [P, P'] using
        HasDerivAt.fun_sum fun k (_ : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) =>
        show HasDerivAt (fun s : ℝ => ((w N k : ℝ) : ℂ) * c k *
            Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
          (((w N k : ℝ) : ℂ) * c k * (Complex.I * (k : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t from by
          have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ))
              (Complex.I * (k : ℂ)) t := by
            simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
              (Complex.I * (k : ℂ))
          have h2 := (h1.cexp).const_mul (((w N k : ℝ) : ℂ) * c k)
          exact h2.congr_deriv (by ring)
    have hP'c : Continuous (P' N) := continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    rw [c1_loop_enclosedArea hr hα₁ hα₂ (hfn_hold N)
      (fun t => complexLoopToCircle_circleMk hr (hPper N) t) hP'c hPd]
    have him_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (P N t) * P' N t).im) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (P N t) * P' N t).im := by
      have hPc : Continuous (P N) := continuous_iff_continuousAt.2 fun t => (hPd t).continuousAt
      exact (Complex.imCLM.intervalIntegral_comp_comm
        (((Complex.continuous_conj.comp hPc).mul hP'c).intervalIntegrable _ _))
    rw [him_eq]
    have horth : (∫ t in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (P N t) * P' N t) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k : ℂ) *
            (((w N k ^ 2 * ‖c k‖ ^ 2 : ℝ)) : ℂ) := by
      simp only [P, P', map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum fun j _ => by
        refine Continuous.intervalIntegrable ?_ _ _; fun_prop]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [intervalIntegral.integral_finsetSum fun k _ => by
        refine Continuous.intervalIntegrable ?_ _ _
        fun_prop]
      have hjk : ∀ i : ℤ, (∫ t in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ) (((w N i : ℝ) : ℂ) * c i *
            Complex.exp (Complex.I * (i : ℂ) * (t : ℂ))) *
          (((w N j : ℝ) : ℂ) * c j * (Complex.I * (j : ℂ)) *
            Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)))) =
          if i = j then ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (j : ℂ) *
            (((w N j ^ 2 * ‖c j‖ ^ 2 : ℝ)) : ℂ) else 0 := by
        intro i
        have hrew : ∀ t : ℝ,
            (starRingEnd ℂ) (((w N i : ℝ) : ℂ) * c i *
              Complex.exp (Complex.I * (i : ℂ) * (t : ℂ))) *
            (((w N j : ℝ) : ℂ) * c j * (Complex.I * (j : ℂ)) *
              Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) =
            (((w N i : ℝ) : ℂ) * ((w N j : ℝ) : ℂ) * (starRingEnd ℂ (c i) * c j) *
              (Complex.I * (j : ℂ))) *
              Complex.exp (Complex.I * ((j - i : ℤ) : ℂ) * (t : ℂ)) := fun t => by
          rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
            Complex.conj_I, map_intCast, Complex.conj_ofReal]
          have hex : Complex.exp (-Complex.I * (i : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) =
              Complex.exp (Complex.I * ((j - i : ℤ) : ℂ) * (t : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc _ = (((w N i : ℝ) : ℂ) * ((w N j : ℝ) : ℂ) * (starRingEnd ℂ (c i) * c j) *
                (Complex.I * (j : ℂ))) *
                (Complex.exp (-Complex.I * (i : ℂ) * (t : ℂ)) *
                  Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) := by ring
            _ = _ := by rw [hex]
        simp_rw [hrew, intervalIntegral.integral_const_mul, exp_int_integral, sub_eq_zero]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl,
            mul_comm (starRingEnd ℂ (c i)) (c i), Complex.mul_conj']
          push_cast; ring
        · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero]
      rw [Finset.sum_congr rfl fun i _ => hjk i, Finset.sum_ite_eq' _ j, if_pos hj]
    rw [horth, Complex.im_sum]
    have him_term : ∀ k : ℤ,
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k : ℂ) *
          (((w N k ^ 2 * ‖c k‖ ^ 2 : ℝ)) : ℂ)).im =
        2 * Real.pi * ((k : ℝ) * (w N k ^ 2 * ‖c k‖ ^ 2)) := fun k => by
      rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k : ℂ) *
          (((w N k ^ 2 * ‖c k‖ ^ 2 : ℝ)) : ℂ) =
        (((2 * Real.pi * ((k : ℝ) * (w N k ^ 2 * ‖c k‖ ^ 2)) : ℝ)) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, zero_mul, add_zero]
    simp_rw [him_term, ← Finset.mul_sum]
    ring
  have hsum_abs : Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖ ^ 2) :=
    holder_fourier_summable hr hα₁ hα₂ hf
  have hA_rhs : Filter.Tendsto (fun N : ℕ => enclosedArea r (fn N)) Filter.atTop
      (nhds (Real.pi * ∑' k : ℤ, (k : ℝ) * ‖c k‖ ^ 2)) := by
    simp_rw [hA_fn]
    refine Filter.Tendsto.const_mul Real.pi ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum_s : Summable (fun k : ℤ => (k : ℝ) * ‖c k‖ ^ 2) :=
      Summable.of_norm (hsum_abs.congr fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖c k‖)])
    obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 (Summable.hasSum hsum_abs) (ε / 2) (by positivity)
    have htail : ∀ T : Finset ℤ, S ⊆ T →
        ∑ k ∈ T \ S, |(k : ℝ)| * ‖c k‖ ^ 2 < ε / 2 := fun T hST => by
      have h1 := hS S le_rfl
      rw [Real.dist_eq] at h1
      have h1' : (∑' k : ℤ, |(k : ℝ)| * ‖c k‖ ^ 2) -
          ∑ k ∈ S, |(k : ℝ)| * ‖c k‖ ^ 2 < ε / 2 := (abs_sub_lt_iff.1 h1).2
      have h2 : ∑ k ∈ S, |(k : ℝ)| * ‖c k‖ ^ 2 + ∑ k ∈ T \ S, |(k : ℝ)| * ‖c k‖ ^ 2 ≤
          ∑' k : ℤ, |(k : ℝ)| * ‖c k‖ ^ 2 := by
        rw [add_comm, Finset.sum_sdiff hST]
        exact hsum_abs.sum_le_tsum T fun _ _ => by positivity
      linarith
    have hfin_t : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ S, (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2))
        Filter.atTop (nhds 0) := by
      have hsum0 := tendsto_finsetSum S
        (f := fun (k : ℤ) (N : ℕ) => (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2)) fun k _ => by
        have hw1 : Filter.Tendsto (fun N : ℕ => w N k) Filter.atTop (nhds 1) := by
          have h0 : Filter.Tendsto (fun N : ℕ => |(k : ℝ)| / ((N : ℝ) + 1))
              Filter.atTop (nhds 0) := by
            simpa [div_eq_mul_inv] using
              (tendsto_inv_atTop_zero.comp
                (Filter.tendsto_atTop_add_const_right _ 1
                  tendsto_natCast_atTop_atTop)).const_mul |(k : ℝ)|
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        have h1w : Filter.Tendsto (fun N : ℕ => 1 - w N k ^ 2) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hw1.pow 2)
        simpa only [zero_mul, mul_zero] using (h1w.mul_const (‖c k‖ ^ 2)).const_mul (k : ℝ)
      simpa only [Finset.sum_const_zero] using hsum0
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hfin_t (ε / 2) (by positivity)
    set N₀ : ℕ := max N₁ (S.sup Int.natAbs)
    refine ⟨N₀, fun N hN => ?_⟩
    set IN : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hSIN : S ⊆ IN := fun k hk => by
      have : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans
        ((le_max_right N₁ _).trans hN)
      rw [Finset.mem_Icc]; omega
    have hw_in : ∀ k ∈ IN, w N k ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun k hk => by
      have hkN : |(k : ℝ)| ≤ (N : ℝ) := by exact_mod_cast abs_le.2 (Finset.mem_Icc.1 hk)
      have hw0 : 0 ≤ w N k := sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
      have hwle : w N k ≤ 1 := sub_le_self _ (by positivity)
      exact ⟨sq_nonneg _, by nlinarith⟩
    have hsplit : (∑ k ∈ IN, (k : ℝ) * (w N k ^ 2 * ‖c k‖ ^ 2)) -
        (∑' k : ℤ, (k : ℝ) * ‖c k‖ ^ 2) =
        -(∑ k ∈ S, (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2)) -
          (∑' k : ℤ, if k ∈ S then 0
            else (k : ℝ) * ((1 - (if k ∈ IN then w N k ^ 2 else 0)) * ‖c k‖ ^ 2)) := by
      have hIN_sum : (∑ k ∈ IN, (k : ℝ) * (w N k ^ 2 * ‖c k‖ ^ 2)) =
          ∑' k : ℤ, (k : ℝ) * ((if k ∈ IN then w N k ^ 2 else 0) * ‖c k‖ ^ 2) := by
        rw [tsum_eq_sum (s := IN) fun k hk => by simp [hk]]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      have hS_sum : (∑ k ∈ S, (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2)) =
          ∑' k : ℤ, if k ∈ S then (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2) else 0 := by
        rw [tsum_eq_sum (s := S) fun k hk => if_neg hk]
        exact Finset.sum_congr rfl fun k hk => (if_pos hk).symm
      have hs_in : Summable
          (fun k : ℤ => (k : ℝ) * ((if k ∈ IN then w N k ^ 2 else 0) * ‖c k‖ ^ 2)) :=
        summable_of_ne_finset_zero (s := IN) fun k hk => by simp [hk]
      have hs_S : Summable
          (fun k : ℤ => if k ∈ S then (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2) else 0) :=
        summable_of_ne_finset_zero (s := S) fun k hk => if_neg hk
      rw [hIN_sum, ← hs_in.tsum_sub hsum_s, hS_sum]
      have hpt : ∀ k : ℤ,
          (k : ℝ) * ((if k ∈ IN then w N k ^ 2 else 0) * ‖c k‖ ^ 2) - (k : ℝ) * ‖c k‖ ^ 2 =
          -(if k ∈ S then (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2) else 0) -
            (if k ∈ S then 0
              else (k : ℝ) * ((1 - (if k ∈ IN then w N k ^ 2 else 0)) * ‖c k‖ ^ 2)) := fun k => by
        by_cases hkS : k ∈ S
        · simp only [if_pos hkS, if_pos (hSIN hkS)]; ring
        · simp only [if_neg hkS]; ring
      have hs_rem : Summable (fun k : ℤ => if k ∈ S then 0
          else (k : ℝ) * ((1 - (if k ∈ IN then w N k ^ 2 else 0)) * ‖c k‖ ^ 2)) := by
        refine (hs_S.add (hs_in.sub hsum_s)).neg.congr fun k => by specialize hpt k; linarith
      simp_rw [hpt]
      rw [hs_S.neg.tsum_sub hs_rem, tsum_neg]
    have hrem_le : |∑' k : ℤ, if k ∈ S then 0
        else (k : ℝ) * ((1 - (if k ∈ IN then w N k ^ 2 else 0)) * ‖c k‖ ^ 2)| ≤ ε / 2 := by
      set rfn : ℤ → ℝ := fun k => if k ∈ S then 0
        else (k : ℝ) * ((1 - (if k ∈ IN then w N k ^ 2 else 0)) * ‖c k‖ ^ 2)
      have hr_le : ∀ k : ℤ, ‖rfn k‖ ≤ if k ∈ S then 0 else |(k : ℝ)| * ‖c k‖ ^ 2 := fun k => by
        by_cases hkS : k ∈ S
        · simp [rfn, hkS]
        · have hb : |1 - (if k ∈ IN then w N k ^ 2 else 0)| ≤ 1 := by
            by_cases hkI : k ∈ IN
            · rw [if_pos hkI, abs_of_nonneg (by linarith [(hw_in k hkI).2])]
              linarith [(hw_in k hkI).1]
            · simp [hkI]
          simp only [rfn, if_neg hkS, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖c k‖),
            mul_left_comm |(k : ℝ)|]
          exact mul_le_of_le_one_left (by positivity) hb
      have hmaj : Summable (fun k : ℤ => if k ∈ S then (0 : ℝ) else |(k : ℝ)| * ‖c k‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> [positivity; exact le_rfl]) hsum_abs
      have hr_sum : Summable (fun k : ℤ => ‖rfn k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hr_le hmaj
      refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hr_sum).trans ?_
      refine (hr_sum.tsum_le_tsum hr_le hmaj).trans ?_
      refine hmaj.tsum_le_of_sum_le fun T => ?_
      have : (∑ k ∈ T, if k ∈ S then (0 : ℝ) else |(k : ℝ)| * ‖c k‖ ^ 2) ≤
          ∑ k ∈ (T ∪ S) \ S, |(k : ℝ)| * ‖c k‖ ^ 2 := by
        have hite : ∀ k : ℤ, (if k ∈ S then (0 : ℝ) else |(k : ℝ)| * ‖c k‖ ^ 2) =
            (if k ∉ S then |(k : ℝ)| * ‖c k‖ ^ 2 else 0) := fun k => by
          by_cases hk : k ∈ S <;> simp [hk]
        simp_rw [hite, ← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_sdiff.2
            ⟨Finset.mem_union_left S (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2⟩)
          fun _ _ _ => by positivity
      exact this.trans (htail (T ∪ S) Finset.subset_union_right).le
    have hfin_lt : |∑ k ∈ S, (k : ℝ) * ((1 - w N k ^ 2) * ‖c k‖ ^ 2)| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N ((le_max_left _ _).trans hN)
    rw [Real.dist_eq, hsplit, sub_eq_add_neg]
    exact lt_of_le_of_lt (abs_add_le _ _) (by rw [abs_neg, abs_neg]; linarith)
  exact tendsto_nhds_unique (enclosedArea_uniform_converge hr hα₁ hα₂ hfn_hold hf hunif) hA_rhs

private lemma holder_enclosedArea_perturb_sign {r α : ℝ} (hr : 0 < r)
    (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    (σ : ℝ) {W W' : ℝ → ℂ} (hWper : Function.Periodic W (2 * Real.pi))
    (hW'c : Continuous W') (hWd : ∀ t : ℝ, HasDerivAt W (W' t) t)
    (hg_pos : IsHolderCurve r α
      (complexLoopToCircle r (fun t => (σ : ℂ) * toComplexVec (f (circleMk hr.le t)) + W t)))
    (hg_neg : IsHolderCurve r α
      (complexLoopToCircle r (fun t => (σ : ℂ) * toComplexVec (f (circleMk hr.le t)) - W t))) :
    ∃ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
      IsHolderCurve r α g ∧
        σ ^ 2 * enclosedArea r f +
          (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (W t) * W' t).im ≤
            enclosedArea r g := by
  have hα : 0 < α := by linarith
  set F : ℝ → ℂ := fun t => toComplexVec (f (circleMk hr.le t))
  have hFper : Function.Periodic F (2 * Real.pi) := fun t => by
    simp only [F, circleMk_periodic hr.le t]
  set gp := complexLoopToCircle r (fun t => (σ : ℂ) * F t + W t)
  set gm := complexLoopToCircle r (fun t => (σ : ℂ) * F t - W t)
  -- Scale W down so `s • W` is α-Hölder, applying Parseval–Green and C¹ Green's formula to it
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hW'c.norm.continuousOn
  have hW'per : Function.Periodic W' (2 * Real.pi) := fun t => by
    have h1 : HasDerivAt (fun u => W (u + 2 * Real.pi)) (W' (t + 2 * Real.pi)) t := by
      simpa using (hWd (t + 2 * Real.pi)).comp_add_const t (2 * Real.pi)
    have h2 : HasDerivAt (fun u => W (u + 2 * Real.pi)) (W' t) t := by
      simpa only [funext hWper] using hWd t
    exact h1.unique h2
  set L : ℝ := ‖W' tM‖ + 1
  have hLp : 0 < L := by linarith [norm_nonneg (W' tM)]
  have hW'b : ∀ t : ℝ, ‖W' t‖ ≤ L := fun t => by
    set u := t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hu : u ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨sub_nonneg.2 ((le_div_iff₀' h2pi).1 (Int.floor_le _)),
        (sub_le_iff_le_add'.2 (by
          have := (div_lt_iff₀' h2pi).1 (Int.lt_floor_add_one (t / (2 * Real.pi)))
          linarith))⟩
    have heq : W' u = W' t := by
      simpa [u, mul_comm (2 * Real.pi), sub_eq_add_neg] using
        (hW'per.int_mul (-⌊t / (2 * Real.pi)⌋)) t
    rw [← heq]
    linarith [show ‖W' u‖ ≤ ‖W' tM‖ from htM hu]
  set s : ℝ := (L * (Real.pi * r) ^ (1 - α) / r)⁻¹
  have hsp : 0 < s := by positivity
  set gw := complexLoopToCircle r (fun t => (s : ℂ) * W t)
  have hgw : IsHolderCurve r α gw := by
    rw [isHolderCurve_iff_shift hr hα]
    intro t h hh
    have hper_s : Function.Periodic (fun u => (s : ℂ) * W u) (2 * Real.pi) :=
      fun u => by simp [hWper u]
    rw [← toComplexVec_norm, toComplexVec_sub,
      complexLoopToCircle_circleMk hr hper_s (t + h),
      complexLoopToCircle_circleMk hr hper_s t, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hsp.le]
    have hlip : ‖W (t + h) - W t‖ ≤ L * h := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := W) (f' := W') (s := Set.Icc t (t + h)) (C := L)
        (fun u _ => (hWd u).hasDerivWithinAt) (fun u _ => hW'b u) (convex_Icc _ _)
        ⟨le_rfl, by linarith [hh.1]⟩ ⟨by linarith [hh.1], le_rfl⟩
      simpa [abs_of_pos hh.1] using this
    calc s * ‖W (t + h) - W t‖ ≤ s * (L * h) := mul_le_mul_of_nonneg_left hlip hsp.le
      _ = (r * h) ^ (1 - α) / (Real.pi * r) ^ (1 - α) * (r * h) ^ α := by
          have hrha : (r * h) ^ (1 - α) * (r * h) ^ α = r * h := by
            rw [← Real.rpow_add (mul_pos hr hh.1), sub_add_cancel, Real.rpow_one]
          have hrhp : 0 < r * h := mul_pos hr hh.1
          have hprp : 0 < (Real.pi * r) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
          simp only [s]
          field_simp [hLp.ne', hr.ne', hprp.ne']
          linarith [hrha]
      _ ≤ 1 * (r * h) ^ α := by
          have hrhp : 0 < r * h := mul_pos hr hh.1
          have hprp : 0 < (Real.pi * r) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
          refine mul_le_mul_of_nonneg_right ((div_le_one hprp).2 ?_) (Real.rpow_nonneg hrhp.le α)
          exact Real.rpow_le_rpow hrhp.le (by nlinarith [hh.2]) (by linarith)
      _ = (r * h) ^ α := one_mul _
  have hper_s : Function.Periodic (fun u => (s : ℂ) * W u) (2 * Real.pi) :=
    fun u => by simp [hWper u]
  have hAw_c1 : enclosedArea r gw =
      s ^ 2 * ((1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (W t) * W' t).im) := by
    rw [c1_loop_enclosedArea hr hα₁ hα₂ hgw
      (fun t => complexLoopToCircle_circleMk hr hper_s t)
      (hW'c.const_mul (s : ℂ)) (fun t => (hWd t).const_mul (s : ℂ))]
    have hrew : ∀ t : ℝ, (starRingEnd ℂ ((s : ℂ) * W t) * ((s : ℂ) * W' t)).im =
        s ^ 2 * (starRingEnd ℂ (W t) * W' t).im := fun t => by
      rw [map_mul, Complex.conj_ofReal,
        show (s : ℂ) * (starRingEnd ℂ) (W t) * ((s : ℂ) * W' t) =
          ((s ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (W t) * W' t) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    ring
  have hAw_pg := holder_parseval_green hr hα₁ hα₂ hgw
  set cw : ℤ → ℂ := fun k => ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), W t * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))
  have hcw_eq : ∀ k : ℤ, loopFourierCoeff r gw k = (s : ℂ) * cw k := fun k => by
    rw [loopFourierCoeff_eq hr gw k]
    simp_rw [show ∀ t, toComplexVec (gw (circleMk hr.le t)) = (s : ℂ) * W t from
      complexLoopToCircle_circleMk hr hper_s, mul_assoc, intervalIntegral.integral_const_mul]
    simp only [cw, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ) (s : ℂ)]
  have hcw_sum : Summable (fun k : ℤ => (k : ℝ) * ‖cw k‖ ^ 2) := by
    have hs1 : Summable (fun k : ℤ => |(k : ℝ)| * ‖loopFourierCoeff r gw k‖ ^ 2) :=
      holder_fourier_summable hr hα₁ hα₂ hgw
    have hs2 :
        Summable (fun k : ℤ => s⁻¹ ^ 2 * (|(k : ℝ)| * ‖loopFourierCoeff r gw k‖ ^ 2)) :=
      hs1.mul_left (s⁻¹ ^ 2)
    refine Summable.of_norm (hs2.congr fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq _, hcw_eq k, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hsp.le, mul_pow]
    field_simp [hsp.ne']
  have hW_int : (1 / 2) * (∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (W t) * W' t).im) =
      Real.pi * ∑' k : ℤ, (k : ℝ) * ‖cw k‖ ^ 2 := by
    have : s ^ 2 * ((1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (W t) * W' t).im) =
        s ^ 2 * (Real.pi * ∑' k : ℤ, (k : ℝ) * ‖cw k‖ ^ 2) := by
      rw [← hAw_c1, hAw_pg]
      have hterm : ∀ k : ℤ, (k : ℝ) * ‖loopFourierCoeff r gw k‖ ^ 2 =
          s ^ 2 * ((k : ℝ) * ‖cw k‖ ^ 2) := fun k => by
        rw [hcw_eq k, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsp.le, mul_pow]; ring
      simp_rw [hterm, tsum_mul_left]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hsp.ne') this
  have htc : Continuous toComplexVec := toComplexVec_continuous
  have hFc : Continuous F :=
    htc.comp ((holder_continuous hr hα hf).comp (circleMk_continuous hr.le))
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hWd t).continuousAt
  have hcp : ∀ k : ℤ, loopFourierCoeff r gp k = (σ : ℂ) * loopFourierCoeff r f k + cw k := by
    intro k
    have hp : Function.Periodic (fun t => (σ : ℂ) * F t + W t) (2 * Real.pi) :=
      fun t => by simp [hFper t, hWper t]
    rw [loopFourierCoeff_eq hr gp k, loopFourierCoeff_eq hr f k]
    simp_rw [show ∀ t, toComplexVec (gp (circleMk hr.le t)) = (σ : ℂ) * F t + W t from
      complexLoopToCircle_circleMk hr hp, add_mul, mul_assoc]
    rw [intervalIntegral.integral_add
      (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
      (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop),
      intervalIntegral.integral_const_mul]
    simp only [F, cw, mul_add, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ) (σ : ℂ)]
  have hcm : ∀ k : ℤ, loopFourierCoeff r gm k = (σ : ℂ) * loopFourierCoeff r f k - cw k := by
    intro k
    have hp : Function.Periodic (fun t => (σ : ℂ) * F t - W t) (2 * Real.pi) :=
      fun t => by simp [hFper t, hWper t]
    rw [loopFourierCoeff_eq hr gm k, loopFourierCoeff_eq hr f k]
    simp_rw [show ∀ t, toComplexVec (gm (circleMk hr.le t)) = (σ : ℂ) * F t - W t from
      complexLoopToCircle_circleMk hr hp, sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub
      (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop)
      (by refine Continuous.intervalIntegrable ?_ _ _; fun_prop),
      intervalIntegral.integral_const_mul]
    simp only [F, cw, mul_sub, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ) (σ : ℂ)]
  have hpara : ∀ u v : ℂ, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hcf_sum : Summable (fun k : ℤ => (k : ℝ) * ‖loopFourierCoeff r f k‖ ^ 2) :=
    Summable.of_norm ((holder_fourier_summable hr hα₁ hα₂ hf).congr fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs])
  have hsp_sum : Summable (fun k : ℤ => (k : ℝ) * ‖loopFourierCoeff r gp k‖ ^ 2) :=
    Summable.of_norm ((holder_fourier_summable hr hα₁ hα₂ hg_pos).congr fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs])
  have hsm_sum : Summable (fun k : ℤ => (k : ℝ) * ‖loopFourierCoeff r gm k‖ ^ 2) :=
    Summable.of_norm ((holder_fourier_summable hr hα₁ hα₂ hg_neg).congr fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs])
  have havg : enclosedArea r gp + enclosedArea r gm =
      2 * (σ ^ 2 * enclosedArea r f +
        (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (W t) * W' t).im) := by
    rw [holder_parseval_green hr hα₁ hα₂ hg_pos, holder_parseval_green hr hα₁ hα₂ hg_neg,
      holder_parseval_green hr hα₁ hα₂ hf, hW_int, ← mul_add, ← hsp_sum.tsum_add hsm_sum]
    have hpt : ∀ k : ℤ,
        (k : ℝ) * ‖loopFourierCoeff r gp k‖ ^ 2 + (k : ℝ) * ‖loopFourierCoeff r gm k‖ ^ 2 =
        2 * σ ^ 2 * ((k : ℝ) * ‖loopFourierCoeff r f k‖ ^ 2) +
          2 * ((k : ℝ) * ‖cw k‖ ^ 2) := fun k => by
      rw [← mul_add, hcp k, hcm k, hpara, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    simp_rw [hpt]
    rw [(hcf_sum.mul_left (2 * σ ^ 2)).tsum_add (hcw_sum.mul_left 2), tsum_mul_left, tsum_mul_left]
    ring
  rcases le_total (enclosedArea r gp) (enclosedArea r gm) with hle | hle
  · exact ⟨gm, hg_neg, by linarith⟩
  · exact ⟨gp, hg_pos, by linarith⟩

private lemma enclosedArea_translate {r : ℝ} (hr : 0 < r)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    enclosedArea r (fun x => f x + v) = enclosedArea r f := by
  have hw : ∀ z : EuclideanSpace ℝ (Fin 2),
      windingNumber r (fun x => f x + v) z = windingNumber r f (z + (-v)) := fun z => by
    by_cases hz : z - v ∈ Set.range f
    · have hz' : z ∈ Set.range (fun x => f x + v) := by
        obtain ⟨x, hx⟩ := hz; exact ⟨x, by dsimp only; rw [hx, sub_add_cancel]⟩
      rw [windingNumber_of_mem_range _ _ hz', ← sub_eq_add_neg,
        windingNumber_of_mem_range _ _ hz]
    · have hz' : z ∉ Set.range (fun x => f x + v) := fun ⟨x, hx⟩ =>
        hz ⟨x, eq_sub_of_add_eq hx⟩
      rw [windingNumber_eq_loopWind hr _ hz', ← sub_eq_add_neg,
        windingNumber_eq_loopWind hr _ hz]
      congr 1; ext t; congr 1; abel
  simp only [enclosedArea, hw]
  exact MeasureTheory.integral_add_right_eq_self
    (fun z : EuclideanSpace ℝ (Fin 2) => (windingNumber r f z : ℝ)) (-v)

private lemma unitRescale_mem {r : ℝ} (hr : 0 < r) (x : circleOfRadius r) :
    r⁻¹ • x.1 ∈ circleOfRadius 1 := by
  change ‖r⁻¹ • x.1‖ = 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, x.2, inv_mul_cancel₀ hr.ne']

private noncomputable def rescaleHolderCurve {r : ℝ} (hr : 0 < r) (α : ℝ)
    (f : circleOfRadius 1 → EuclideanSpace ℝ (Fin 2)) (x : circleOfRadius r) :
    EuclideanSpace ℝ (Fin 2) :=
  (r ^ α) • f ⟨r⁻¹ • x.1, unitRescale_mem hr x⟩

private lemma enclosedArea_rescale_domain {r α : ℝ} (hr : 0 < r) (_hα : 0 < α)
    (f : circleOfRadius 1 → EuclideanSpace ℝ (Fin 2)) :
    IsHolderCurve 1 α f ↔ IsHolderCurve r α (rescaleHolderCurve hr α f) := by
  have hdist : ∀ x y : circleOfRadius r,
      circlePathDist r x y =
        r * circlePathDist 1 ⟨r⁻¹ • x.1, unitRescale_mem hr x⟩
          ⟨r⁻¹ • y.1, unitRescale_mem hr y⟩ := fun x y => by
    simp only [circlePathDist, one_mul,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.2 hr),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.2 hr)]
  have hrp : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  constructor
  · intro hf x y
    simp only [rescaleHolderCurve, ← smul_sub, norm_smul, Real.norm_of_nonneg hrp.le, hdist,
      Real.mul_rpow hr.le (circlePathDist_nonneg zero_le_one _ _)]
    exact mul_le_mul_of_nonneg_left (hf _ _) hrp.le
  · intro hf u v
    have hmem : ∀ w : circleOfRadius 1, r • w.1 ∈ circleOfRadius r := fun w => by
      change ‖r • w.1‖ = r
      rw [norm_smul, Real.norm_of_nonneg hr.le, w.2, mul_one]
    have h := hf ⟨r • u.1, hmem u⟩ ⟨r • v.1, hmem v⟩
    have hu : (⟨r⁻¹ • (r • u.1), unitRescale_mem hr ⟨r • u.1, hmem u⟩⟩ : circleOfRadius 1) = u :=
      Subtype.ext (inv_smul_smul₀ hr.ne' u.1)
    have hv : (⟨r⁻¹ • (r • v.1), unitRescale_mem hr ⟨r • v.1, hmem v⟩⟩ : circleOfRadius 1) = v :=
      Subtype.ext (inv_smul_smul₀ hr.ne' v.1)
    simp only [rescaleHolderCurve, hdist, hu, hv, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hrp.le,
      Real.mul_rpow hr.le (circlePathDist_nonneg zero_le_one _ _)] at h
    exact le_of_mul_le_mul_left h hrp

private lemma windingNumber_rescale {r α : ℝ} (hr : 0 < r)
    (f : circleOfRadius 1 → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    windingNumber r (rescaleHolderCurve hr α f) z = windingNumber 1 f ((r ^ α)⁻¹ • z) := by
  set s : ℝ := r ^ α
  have hs : 0 < s := Real.rpow_pos_of_pos hr α
  have hmk : ∀ t : ℝ,
      (⟨r⁻¹ • (circleMk hr.le t).1, unitRescale_mem hr (circleMk hr.le t)⟩ : circleOfRadius 1) =
        circleMk zero_le_one t := fun t => by
    apply Subtype.ext
    simp only [circleMk, circlePt, planeVec_smul, inv_mul_cancel_left₀ hr.ne', one_mul]
  have hmem_iff : z ∈ Set.range (rescaleHolderCurve hr α f) ↔ s⁻¹ • z ∈ Set.range f := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (inv_smul_smul₀ hs.ne' _).symm⟩
    · rintro ⟨u, hu⟩
      have hru : r • u.1 ∈ circleOfRadius r := by
        change ‖r • u.1‖ = r; rw [norm_smul, Real.norm_of_nonneg hr.le, u.2, mul_one]
      refine ⟨⟨r • u.1, hru⟩, ?_⟩
      simp only [rescaleHolderCurve, show (⟨r⁻¹ • (r • u.1), _⟩ : circleOfRadius 1) = u from
        Subtype.ext (inv_smul_smul₀ hr.ne' u.1), hu, smul_inv_smul₀ hs.ne', s]
  by_cases hz : s⁻¹ • z ∈ Set.range f
  · rw [windingNumber_of_mem_range _ _ (hmem_iff.2 hz), windingNumber_of_mem_range _ _ hz]
  · have hz' : z ∉ Set.range (rescaleHolderCurve hr α f) := mt hmem_iff.1 hz
    rw [windingNumber_eq_loopWind hr _ hz', windingNumber_eq_loopWind zero_lt_one _ hz]
    have hmul : ∀ t : ℝ,
        toComplexVec (rescaleHolderCurve hr α f (circleMk hr.le t) - z) =
          (s : ℂ) * toComplexVec (f (circleMk zero_le_one t) - s⁻¹ • z) := fun t => by
      simp only [rescaleHolderCurve, hmk t, s]
      have : s • f (circleMk zero_le_one t) - z =
          s • (f (circleMk zero_le_one t) - s⁻¹ • z) := by
        rw [smul_sub, smul_inv_smul₀ hs.ne']
      rw [this, toComplexVec_smul]
    simp_rw [hmul]
    by_cases hcont : ContinuousOn
        (fun t => toComplexVec (f (circleMk zero_le_one t) - s⁻¹ • z))
        (Set.Icc 0 (2 * Real.pi))
    · exact loopWind_mul_const (Complex.ofReal_ne_zero.2 hs.ne') hcont
        (fun t _ h => hz ⟨circleMk zero_le_one t, sub_eq_zero.1
          (by simpa [toComplexVec_norm] using congrArg norm h)⟩)
        (by rw [show circleMk zero_le_one (2 * Real.pi) = circleMk zero_le_one 0 by
          simpa using circleMk_periodic zero_le_one 0])
    · have hliff : ∀ k : ℤ,
          HasLoopWind (fun t => (s : ℂ) * toComplexVec (f (circleMk zero_le_one t) - s⁻¹ • z)) k ↔
          HasLoopWind (fun t => toComplexVec (f (circleMk zero_le_one t) - s⁻¹ • z)) k := by
        intro k
        simp only [HasLoopWind, IsComplexLift]
        refine and_congr (forall_congr' fun t => imp_congr_right fun _ =>
            ⟨fun h h0 => h (by rw [h0, mul_zero]), mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')⟩)
          (and_congr (mul_right_inj' (Complex.ofReal_ne_zero.2 hs.ne'))
            (exists_congr fun φ => and_congr_left fun _ => and_congr_right fun _ =>
              forall_congr' fun t => imp_congr_right fun _ => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.ofReal_mul, mul_assoc]
        exact mul_right_inj' (Complex.ofReal_ne_zero.2 hs.ne')
      by_cases hex : ∃ k : ℤ,
          HasLoopWind (fun t => toComplexVec (f (circleMk zero_le_one t) - s⁻¹ • z)) k
      · exact (loopWind_eq_of_has ((hliff _).2 hex.choose_spec)).trans
          (loopWind_eq_of_has hex.choose_spec).symm
      · have hex' : ¬ ∃ k : ℤ, HasLoopWind
            (fun t => (s : ℂ) * toComplexVec (f (circleMk zero_le_one t) - s⁻¹ • z)) k :=
          fun ⟨k, hk⟩ => hex ⟨k, (hliff k).1 hk⟩
        simp [loopWind, dif_neg hex, dif_neg hex']

private lemma enclosedArea_rescale_eq {r α : ℝ} (hr : 0 < r) (_hα : 0 < α)
    (f : circleOfRadius 1 → EuclideanSpace ℝ (Fin 2)) :
    enclosedArea r (rescaleHolderCurve hr α f) = r ^ (2 * α) * enclosedArea 1 f := by
  simp only [enclosedArea, windingNumber_rescale hr f]
  have hsc := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg MeasureTheory.volume
    (fun z : EuclideanSpace ℝ (Fin 2) => (windingNumber 1 f z : ℝ)) (Real.rpow_nonneg hr.le α)
  rw [hsc,
    finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast (r ^ α) 2,
    ← Real.rpow_mul hr.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]

private lemma unsignedEnclosedArea_rescale_eq {r α : ℝ} (hr : 0 < r) (_hα : 0 < α)
    (f : circleOfRadius 1 → EuclideanSpace ℝ (Fin 2)) :
    unsignedEnclosedArea r (rescaleHolderCurve hr α f) =
      r ^ (2 * α) * unsignedEnclosedArea 1 f := by
  simp only [unsignedEnclosedArea, windingNumber_rescale hr f]
  have hsc := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg MeasureTheory.volume
    (fun z : EuclideanSpace ℝ (Fin 2) => |(windingNumber 1 f z : ℝ)|) (Real.rpow_nonneg hr.le α)
  rw [hsc,
    finrank_euclideanSpace_fin, smul_eq_mul, ← Real.rpow_natCast (r ^ α) 2,
    ← Real.rpow_mul hr.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]

private lemma holder_set_nonempty (r α : ℝ) :
    ({A : ℝ | ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
      IsHolderCurve r α f ∧ A = enclosedArea r f}).Nonempty := by
  by_cases hr : 0 ≤ r
  · refine ⟨enclosedArea r (fun _ => 0), fun _ => 0, fun x y => ?_, rfl⟩
    rw [sub_self, norm_zero]
    exact Real.rpow_nonneg (circlePathDist_nonneg hr x y) α
  · have hemp : IsEmpty (circleOfRadius r) :=
      ⟨fun x => hr (le_trans (norm_nonneg x.1) x.2.le)⟩
    exact ⟨enclosedArea r (fun _ => 0), fun _ => 0, fun x => False.elim (hemp.false x), rfl⟩

private lemma holder_enclosedArea_bddAbove {r α : ℝ} (hr : 0 < r)
    (hα₁ : 1 / 2 < α) (hα₂ : α < 1) :
    BddAbove {A : ℝ | ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
      IsHolderCurve r α f ∧ A = enclosedArea r f} := by
  refine ⟨Real.pi * ((Real.pi * r / 2) ^ (2 * α) / (1 - (2 : ℝ) ^ (1 - 2 * α))), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [holder_parseval_green hr hα₁ hα₂ hf]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  obtain ⟨hsum, hle⟩ := holder_fourier_tsum_le hr hα₁ hα₂ hf
  have hsum' : Summable (fun k : ℤ => (k : ℝ) * ‖loopFourierCoeff r f k‖ ^ 2) :=
    Summable.of_norm (hsum.congr fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs])
  exact (hsum'.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    hsum).trans hle

private lemma maxEnclosedArea_scale {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1) :
    maxEnclosedArea r α = r ^ (2 * α) * maxEnclosedArea 1 α := by
  have hα : 0 < α := by linarith
  have hrp : 0 < r ^ (2 * α) := Real.rpow_pos_of_pos hr (2 * α)
  unfold maxEnclosedArea
  refine le_antisymm ?_ ?_
  · refine csSup_le (holder_set_nonempty r α) ?_
    rintro _ ⟨g, hg, rfl⟩
    have hmem : ∀ u : circleOfRadius 1, r • u.1 ∈ circleOfRadius r := fun u => by
      change ‖r • u.1‖ = r; rw [norm_smul, Real.norm_of_nonneg hr.le, u.2, mul_one]
    set f : circleOfRadius 1 → EuclideanSpace ℝ (Fin 2) :=
      fun u => (r ^ α)⁻¹ • g ⟨r • u.1, hmem u⟩
    have hgf : rescaleHolderCurve hr α f = g := funext fun x => by
      simp only [rescaleHolderCurve, f, smul_inv_smul₀ (Real.rpow_pos_of_pos hr α).ne']
      exact congrArg g (Subtype.ext (smul_inv_smul₀ hr.ne' x.1))
    have hf : IsHolderCurve 1 α f :=
      (enclosedArea_rescale_domain hr hα f).2 (by rwa [hgf])
    rw [← hgf, enclosedArea_rescale_eq hr hα f]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (holder_enclosedArea_bddAbove zero_lt_one hα₁ hα₂) ⟨f, hf, rfl⟩) hrp.le
  · rw [← le_div_iff₀' hrp]
    refine csSup_le (holder_set_nonempty 1 α) ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [le_div_iff₀' hrp, ← enclosedArea_rescale_eq hr hα f]
    exact le_csSup (holder_enclosedArea_bddAbove hr hα₁ hα₂)
      ⟨rescaleHolderCurve hr α f, (enclosedArea_rescale_domain hr hα f).1 hf, rfl⟩

/-- **Well-posedness, dyadic `L¹` integrability, Parseval–Green identity, and exact scaling.**
For every radius `r > 0`, every Hölder exponent `α ∈ (1/2, 1)`, and every map `f : S_r → ℝ²`
satisfying `IsHolderCurve r α f` (with no a priori regularity or simplicity assumptions):
1. `f` is continuous and `f(S_r)` has two-dimensional Lebesgue measure zero;
2. both `windingNumber r f` and `|windingNumber r f|` are Lebesgue integrable on `ℝ²`, with
   `|enclosedArea r f| ≤ unsignedEnclosedArea r f`;
3. the weighted Fourier series `∑_{k ∈ ℤ} |k| ‖ĉ_k(f)‖²` is summable and the signed enclosed area
   satisfies the Parseval–Green identity `enclosedArea r f = π ∑_{k ∈ ℤ} k ‖ĉ_k(f)‖²`;
4. `enclosedArea r` is translation-invariant and `maxEnclosedArea r α = r^{2α} maxEnclosedArea 1 α`.
-/
theorem holder_loop_well_posed_and_parseval_green {r α : ℝ} (hr : 0 < r)
    (hα₁ : 1 / 2 < α) (hα₂ : α < 1) :
    (∀ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2), IsHolderCurve r α f →
      Continuous f ∧
        MeasureTheory.volume (Set.range f) = 0 ∧
        MeasureTheory.Integrable (fun z => (windingNumber r f z : ℝ)) MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun z => |(windingNumber r f z : ℝ)|) MeasureTheory.volume ∧
        |enclosedArea r f| ≤ unsignedEnclosedArea r f ∧
        Summable (fun k : ℤ => |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) ∧
        enclosedArea r f =
          Real.pi * ∑' k : ℤ, (k : ℝ) * ‖loopFourierCoeff r f k‖ ^ 2 ∧
        ∀ v : EuclideanSpace ℝ (Fin 2),
          enclosedArea r (fun x => f x + v) = enclosedArea r f) ∧
    maxEnclosedArea r α = r ^ (2 * α) * maxEnclosedArea 1 α :=
  ⟨fun f hf =>
    ⟨holder_continuous hr (by linarith) hf,
      holder_range_volume_zero hr hα₁ hf,
      holder_winding_integrable hr hα₁ hα₂ hf,
      holder_winding_abs_integrable hr hα₁ hα₂ hf,
      enclosedArea_abs_le_unsigned hr hα₁ hα₂ hf,
      holder_fourier_summable hr hα₁ hα₂ hf,
      holder_parseval_green hr hα₁ hα₂ hf,
      enclosedArea_translate hr f⟩,
    maxEnclosedArea_scale hr hα₁ hα₂⟩

/-! ### Pillar 2: Optimal circles, unimodality, non-optimality, and star-shaped rigidity -/

section

open Real Set Filter intervalIntegral
open MeasureTheory (volume)
open Complex (I conj_ofReal ofReal_re ofReal_im exp_ofReal_mul_I_re exp_ofReal_mul_I_im)
open Function (Periodic)

private noncomputable abbrev p2_R (α : ℝ) : ℝ := optimalCircleRadius α
private abbrev p2_E : Type := EuclideanSpace ℝ (Fin 2)
private lemma p2_ci {c a b : ℝ} : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
  continuous_const.intervalIntegrable a b
private lemma p2_ii {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} :
    IntervalIntegrable g volume a b := hg.intervalIntegrable a b

private lemma p2_π3 : (3 : ℝ) < π := by
  linarith [sin_pi_div_six ▸ sin_lt (show 0 < π / 6 by linarith [pi_pos])]

private lemma p2_rp2 {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← rpow_natCast (x ^ a) 2, ← rpow_mul hx]
  congr 1; push_cast; ring

private lemma p2_sh2 (x : ℝ) : 2 * sin (x / 2) ^ 2 = 1 - cos x := by
  have h := cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h
  linarith [cos_sq_add_sin_sq (x / 2)]

private lemma p2_shp {x : ℝ} (hx : x ∈ Ioc 0 π) : 0 < sin (x / 2) :=
  sin_pos_of_pos_of_lt_pi (half_pos hx.1) (by linarith [hx.1, hx.2])

private lemma p2_in1 {b : ℝ} (hb : b < 1) : Ioo b 1 ∈ nhdsWithin (1 : ℝ) (Iio 1) :=
  mem_of_superset (inter_mem_nhdsWithin (Iio (1 : ℝ)) (Ioi_mem_nhds hb)) (fun _ h => ⟨h.2, h.1⟩)

private noncomputable def p2_κ (u : ℝ) : ℝ := u * cos u / sin u

private lemma p2_dκ {u : ℝ} (hu : sin u ≠ 0) :
    HasDerivAt p2_κ ((sin (2 * u) - 2 * u) / (2 * sin u ^ 2)) u := by
  refine (((hasDerivAt_id' u).mul (Real.hasDerivAt_cos u)).div
    (Real.hasDerivAt_sin u) hu).congr_deriv ?_
  have hs2 : sin u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [Pi.mul_apply, div_eq_div_iff hs2 (mul_ne_zero two_ne_zero hs2), sin_two_mul]
  linear_combination -2 * u * sin u ^ 2 * cos_sq_add_sin_sq u

private lemma p2_κc : ContinuousOn p2_κ (Ioc 0 (π / 2)) :=
  fun u hu => ((continuousAt_id.mul Real.continuous_cos.continuousAt).div
    Real.continuous_sin.continuousAt
    (sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])).ne').continuousWithinAt

private lemma p2_κa : StrictAntiOn p2_κ (Ioc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / 2)) p2_κc ?_
  rw [interior_Ioc]
  intro u hu
  have hsin : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
  rw [(p2_dκ hsin.ne').deriv]
  exact div_neg_of_neg_of_pos (by linarith [sin_lt (show 0 < 2 * u by linarith [hu.1])])
    (by positivity)

private lemma p2_ssb {u : ℝ} (hu : u ∈ Ioc 0 (π / 2)) :
    0 < sin u - u * cos u ∧ sin u - u * cos u < u ^ 3 := by
  have h1 : StrictMonoOn (fun x : ℝ => sin x - x * cos x) (Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) (by fun_prop) ?_
    rw [interior_Icc]
    intro x hx
    have hd : HasDerivAt (fun y : ℝ => sin y - y * cos y) (x * sin x) x :=
      ((Real.hasDerivAt_sin x).sub
        ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos]))
  have h2 : StrictMonoOn (fun x : ℝ => x ^ 3 - (sin x - x * cos x)) (Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) (by fun_prop) ?_
    rw [interior_Icc]
    intro x hx
    have hd : HasDerivAt (fun y : ℝ => y ^ 3 - (sin y - y * cos y))
        (x * (3 * x - sin x)) x := ((hasDerivAt_pow 3 x).sub ((Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)))).congr_deriv (by push_cast; ring)
    rw [hd.deriv]
    exact mul_pos hx.1 (by linarith [sin_lt hx.1, hx.1])
  have h0 : (0 : ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by linarith [pi_pos]⟩
  have ha := h1 h0 ⟨hu.1.le, hu.2⟩ hu.1
  have hb := h2 h0 ⟨hu.1.le, hu.2⟩ hu.1
  simp only [sin_zero, zero_mul, sub_zero] at ha hb
  exact ⟨ha, by norm_num at hb; linarith⟩

private lemma p2_κ1 {u : ℝ} (hu : u ∈ Ioc 0 (π / 2)) : p2_κ u < 1 := by
  rw [p2_κ, div_lt_one (sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos]))]
  linarith [(p2_ssb hu).1]

private lemma p2_θu {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃! θ : ℝ, θ ∈ Ioo 0 π ∧ (θ / 2) * cos (θ / 2) = α * sin (θ / 2) := by
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp Real.continuous_cos.continuousAt
    (1 - α) (sub_pos.mpr hα₁)
  set u₁ := min (δ / 2) (π / 4)
  have hu₁ : 0 < u₁ := lt_min (half_pos hδ) (by linarith [pi_pos])
  have hu₁l : u₁ < π / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
  have hc := hδc (show dist u₁ 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu₁]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  rw [cos_zero, Real.dist_eq] at hc
  have hcg : α < cos u₁ := by linarith [(abs_lt.mp hc).1]
  have hsu₁ : 0 < sin u₁ := sin_pos_of_pos_of_lt_pi hu₁ (by linarith [pi_pos])
  have hku₁ : α < p2_κ u₁ := by
    have hgt1 : 1 < u₁ / sin u₁ := (one_lt_div hsu₁).mpr (sin_lt hu₁)
    rw [p2_κ, mul_div_right_comm]
    nlinarith [lt_trans hα₀ hcg]
  have hk_end : p2_κ (π / 2) = 0 := by simp [p2_κ]
  obtain ⟨u, hu_mem, hku⟩ := intermediate_value_Icc' hu₁l.le
    (p2_κc.mono (fun _ hx => ⟨lt_of_lt_of_le hu₁ hx.1, hx.2⟩))
    ⟨hk_end.symm ▸ hα₀.le, hku₁.le⟩
  have hu_lt : u < π / 2 :=
    lt_of_le_of_ne hu_mem.2 (fun he => hα₀.ne (by rw [he, hk_end] at hku; exact hku))
  have hu_pos : 0 < u := lt_of_lt_of_le hu₁ hu_mem.1
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu_pos (by linarith [pi_pos])
  refine ⟨2 * u, ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · rw [show 2 * u / 2 = u by ring]
    exact (div_eq_iff hsu.ne').mp hku
  · rintro θ ⟨hθ, hθeq⟩
    have hkθ : p2_κ (θ / 2) = α := (div_eq_iff (p2_shp ⟨hθ.1, hθ.2.le⟩).ne').mpr hθeq
    have heq := p2_κa.injOn
      ⟨half_pos hθ.1, by linarith [hθ.2]⟩ ⟨hu_pos, hu_lt.le⟩ (hkθ.trans hku.symm)
    linarith

private noncomputable def p2_θ (α : ℝ) : ℝ :=
  @dite ℝ (0 < α ∧ α < 1) (Classical.propDecidable _)
    (fun h => Classical.choose (p2_θu h.1 h.2)) (fun _ => 1)

private lemma p2_θs {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : p2_θ α ∈ Ioo 0 π ∧
      (p2_θ α / 2) * cos (p2_θ α / 2) = α * sin (p2_θ α / 2) := by
  have h : 0 < α ∧ α < 1 := ⟨hα₀, hα₁⟩
  rw [show p2_θ α = Classical.choose (p2_θu h.1 h.2) from dif_pos h]
  exact (Classical.choose_spec (p2_θu h.1 h.2)).1

private lemma p2_θk {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : p2_κ (p2_θ α / 2) = α := by
  obtain ⟨hθ, hrt⟩ := p2_θs hα₀ hα₁
  exact (div_eq_iff (p2_shp ⟨hθ.1, hθ.2.le⟩).ne').mpr hrt

private noncomputable def p2_rf (α φ : ℝ) : ℝ := φ ^ α / (2 * sin (φ / 2))

private lemma p2_rfc (α : ℝ) : ContinuousOn (p2_rf α) (Ioc 0 π) := fun φ hφ =>
  ((Real.continuousAt_rpow_const φ α (Or.inl hφ.1.ne')).div
    ((show Continuous fun x => 2 * sin (x / 2) by fun_prop).continuousAt)
    (mul_ne_zero two_ne_zero (p2_shp hφ).ne')).continuousWithinAt

private lemma p2_drf {α φ : ℝ} (hφ : φ ∈ Ioo 0 π) : HasDerivAt (p2_rf α)
      (2 * φ ^ (α - 1) * sin (φ / 2) * (α - p2_κ (φ / 2)) / (2 * sin (φ / 2)) ^ 2) φ := by
  have hsne : sin (φ / 2) ≠ 0 := (p2_shp ⟨hφ.1, hφ.2.le⟩).ne'
  have hnum := Real.hasDerivAt_rpow_const (x := φ) (p := α) (Or.inl hφ.1.ne')
  have hden : HasDerivAt (fun x : ℝ => 2 * sin (x / 2)) (cos (φ / 2)) φ :=
    (((hasDerivAt_id' φ).div_const 2).sin.const_mul 2).congr_deriv (by ring)
  refine (hnum.div hden (mul_ne_zero two_ne_zero hsne)).congr_deriv ?_
  congr 1
  have hrp : φ ^ α = φ ^ (α - 1) * φ := by
    rw [rpow_sub_one hφ.1.ne', div_mul_cancel₀ _ hφ.1.ne']
  have hkc : sin (φ / 2) * p2_κ (φ / 2) = (φ / 2) * cos (φ / 2) := mul_div_cancel₀ _ hsne
  rw [hrp]
  linear_combination 2 * φ ^ (α - 1) * hkc

private lemma p2_rsp {α θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hrt : (θ / 2) * cos (θ / 2) = α * sin (θ / 2)) :
    0 < p2_R α ∧ p2_R α = θ ^ α / (2 * sin (θ / 2)) ∧
      ∀ φ ∈ Ioc 0 π, φ ≠ θ → p2_R α < φ ^ α / (2 * sin (φ / 2)) := by
  have hsθ : 0 < sin (θ / 2) := p2_shp ⟨hθ.1, hθ.2.le⟩
  have hkθ : p2_κ (θ / 2) = α := (div_eq_iff hsθ.ne').mpr hrt
  have hanti : StrictAntiOn (p2_rf α) (Ioc 0 θ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 θ)
      ((p2_rfc α).mono (Ioc_subset_Ioc_right hθ.2.le)) ?_
    rw [interior_Ioc]
    intro φ hφ
    have hφπ : φ ∈ Ioo 0 π := ⟨hφ.1, lt_trans hφ.2 hθ.2⟩
    rw [(p2_drf hφπ).deriv]
    have hsφ := p2_shp ⟨hφ.1, hφπ.2.le⟩
    have hrp := rpow_pos_of_pos hφ.1 (α - 1)
    have hklt : α < p2_κ (φ / 2) := hkθ ▸ p2_κa
      ⟨half_pos hφ.1, by linarith [hφπ.2]⟩ ⟨half_pos hθ.1, by linarith [hθ.2]⟩ (by linarith [hφ.2])
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hklt)) (by positivity)
  have hmono : StrictMonoOn (p2_rf α) (Icc θ π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc θ π)
      ((p2_rfc α).mono (fun _ hx => ⟨lt_of_lt_of_le hθ.1 hx.1, hx.2⟩)) ?_
    rw [interior_Icc]
    intro φ hφ
    have hφπ : φ ∈ Ioo 0 π := ⟨lt_trans hθ.1 hφ.1, hφ.2⟩
    rw [(p2_drf hφπ).deriv]
    have hsφ := p2_shp ⟨hφπ.1, hφ.2.le⟩
    have hrp := rpow_pos_of_pos hφπ.1 (α - 1)
    have hkgt : p2_κ (φ / 2) < α := hkθ ▸ p2_κa
      ⟨half_pos hθ.1, by linarith [hθ.2]⟩ ⟨half_pos hφπ.1, by linarith [hφ.2]⟩ (by linarith [hφ.1])
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr hkgt)) (by positivity)
  have hst : ∀ φ ∈ Ioc 0 π, φ ≠ θ → p2_rf α θ < p2_rf α φ := by
    intro φ hφ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hφ.1, hlt.le⟩ ⟨hθ.1, le_rfl⟩ hlt
    · exact hmono ⟨le_rfl, hθ.2.le⟩ ⟨hgt.le, hφ.2⟩ hgt
  have heq : p2_R α = p2_rf α θ := by
    apply IsLeast.csInf_eq; refine ⟨⟨θ, ⟨hθ.1, hθ.2.le⟩, rfl⟩, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact (eq_or_ne φ θ).elim (fun h => h ▸ le_rfl) (fun h => (hst φ hφ h).le)
  rw [heq]
  exact ⟨div_pos (rpow_pos_of_pos hθ.1 α) (mul_pos two_pos hsθ), rfl, hst⟩

private lemma p2_rp {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : 0 < p2_R α :=
  (p2_rsp (p2_θs hα₀ hα₁).1 (p2_θs hα₀ hα₁).2).1

private lemma p2_rl {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {φ : ℝ} (hφ : φ ∈ Ioc 0 π) :
    p2_R α ≤ φ ^ α / (2 * sin (φ / 2)) := by
  obtain ⟨_, heq, hlt⟩ := p2_rsp (p2_θs hα₀ hα₁).1 (p2_θs hα₀ hα₁).2
  exact (eq_or_ne φ (p2_θ α)).elim (fun h => h ▸ heq.le) (fun h => (hlt φ hφ h).le)

private lemma p2_chn (a b : ℝ) : ‖planeVec (cos a) (sin a) - planeVec (cos b) (sin b)‖ =
      2 * |sin ((a - b) / 2)| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [planeVec_sub, planeVec_norm_sq, mul_pow, sq_abs]
  linear_combination cos_sq_add_sin_sq a + cos_sq_add_sin_sq b +
    2 * cos_sub a b - 2 * p2_sh2 (a - b)

private lemma p2_upr {r α : ℝ} (hr : 0 < r) (hα₀ : 0 < α) (hα₁ : α < 1)
    {c : p2_E} {f : circleOfRadius r → p2_E}
    (hunif : IsUniformCircleParam r c (p2_R α * r ^ α) f) :
    IsHolderCurve r α f ∧ MapsOntoCircle r f ∧ enclosedArea r f = π * p2_R α ^ 2 * r ^ (2 * α) ∧
      unsignedEnclosedArea r f = π * p2_R α ^ 2 * r ^ (2 * α) := by
  obtain ⟨φ₀, hφ₀⟩ := hunif
  set R := p2_R α * r ^ α
  have hR : 0 < R := mul_pos (p2_rp hα₀ hα₁) (rpow_pos_of_pos hr α)
  have hfmk : ∀ t, f (circleMk hr.le t) = c + R • planeVec (cos (t + φ₀)) (sin (t + φ₀)) :=
    fun t => hφ₀ t (circleMk hr.le t) rfl
  have hhold : IsHolderCurve r α f := by
    rw [isHolderCurve_iff_shift hr hα₀ f]
    intro t h hh
    have hsin := p2_shp hh
    rw [hfmk (t + h), hfmk t, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le, p2_chn,
      show (t + h + φ₀ - (t + φ₀)) / 2 = h / 2 by ring, abs_of_pos hsin]
    have hmul := (le_div_iff₀ (mul_pos two_pos hsin)).mp (p2_rl hα₀ hα₁ hh)
    calc R * (2 * sin (h / 2)) = r ^ α * (p2_R α * (2 * sin (h / 2))) := by ring
      _ ≤ r ^ α * h ^ α := mul_le_mul_of_nonneg_left hmul (rpow_nonneg hr.le α)
      _ = (r * h) ^ α := (mul_rpow hr.le hh.1.le).symm
  have honto : MapsOntoCircle r f := by
    refine ⟨c, R, hR, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ := circleMk_surjective hr x
      have hunorm : ‖planeVec (cos (t + φ₀)) (sin (t + φ₀))‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
          (by rw [planeVec_norm_sq, cos_sq_add_sin_sq, one_pow])
      change ‖f (circleMk hr.le t) - c‖ = R
      rw [hfmk t, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, hunorm, mul_one]
    · intro p (hp : ‖p - c‖ = R)
      have hu : R⁻¹ • (p - c) ∈ circleOfRadius 1 := by
        change ‖R⁻¹ • (p - c)‖ = 1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, hp, inv_mul_cancel₀ hR.ne']
      obtain ⟨t, ht⟩ := circleMk_surjective one_pos ⟨R⁻¹ • (p - c), hu⟩
      have hvec : R⁻¹ • (p - c) = planeVec (cos t) (sin t) := by
        simpa [circleMk, circlePt] using congrArg Subtype.val ht.symm
      exact ⟨circleMk hr.le (t - φ₀), by
        rw [hfmk (t - φ₀), sub_add_cancel, ← hvec, smul_inv_smul₀ hR.ne', add_sub_cancel]⟩
  obtain ⟨ha1, ha2⟩ := circle_lift_areas hr hR (φ := fun t => t + φ₀) (m := 1)
    (by fun_prop) (fun t => by push_cast; ring) hfmk
  have hRsq : R ^ 2 = p2_R α ^ 2 * r ^ (2 * α) := by
    rw [mul_pow, p2_rp2 hr.le]
  exact ⟨hhold, honto, by rw [ha1, Int.cast_one, one_mul, hRsq]; ring,
    by rw [ha2, Int.cast_one, abs_one, one_mul, hRsq]; ring⟩

private lemma p2_shi {φ : ℝ → ℝ} (hφ : Continuous φ) {c_per : ℝ}
    (hper : ∀ t, φ (t + 2 * π) = φ t + c_per) (h : ℝ) :
    ∫ t in 0..2 * π, (φ (t + h) - φ t) = h * c_per := by
  have hi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := hφ.intervalIntegrable
  have hsh_i : IntervalIntegrable (fun t => φ (t + h)) volume 0 (2 * π) :=
    (hφ.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hsub := integral_sub hsh_i (hi 0 (2 * π))
  rw [integral_comp_add_right φ h, zero_add] at hsub
  have hadj1 := integral_add_adjacent_intervals (hi 0 h) (hi h (2 * π + h))
  have hadj2 := integral_add_adjacent_intervals (hi 0 (2 * π)) (hi (2 * π) (2 * π + h))
  have hcomp := integral_comp_add_right φ (2 * π) (a := 0) (b := h)
  rw [zero_add, add_comm h (2 * π)] at hcomp
  have hshift : (∫ t in 2 * π..2 * π + h, φ t) = (∫ t in 0..h, φ t) + h * c_per := by
    rw [← hcomp, integral_congr (fun t _ => hper t), integral_add (hi 0 h) p2_ci,
      integral_const, sub_zero, smul_eq_mul]
  linarith

private lemma p2_avg {ψ : ℝ → ℝ} (hψ : Continuous ψ) {v : ℝ}
    (hint : ∫ t in 0..2 * π, ψ t = 2 * π * v) :
    ∃ t₀ ∈ Icc 0 (2 * π), ψ t₀ = v := by
  have hne : (Icc (0 : ℝ) (2 * π)).Nonempty := ⟨0, le_rfl, two_pi_pos.le⟩
  obtain ⟨ta, hta, hmin⟩ := isCompact_Icc.exists_isMinOn hne hψ.continuousOn
  obtain ⟨tb, htb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hψ.continuousOn
  have hlo := integral_mono_on two_pi_pos.le p2_ci (p2_ii hψ) (fun _ ht => hmin ht)
  have hhi := integral_mono_on two_pi_pos.le (p2_ii hψ) p2_ci (fun _ ht => hmax ht)
  rw [integral_const, sub_zero, smul_eq_mul, hint] at hlo hhi
  have hsub : uIcc ta tb ⊆ Icc 0 (2 * π) := uIcc_subset_Icc hta htb
  obtain ⟨t₀, ht₀, hval⟩ := intermediate_value_uIcc (hψ.continuousOn.mono hsub)
    (mem_uIcc_of_le (le_of_mul_le_mul_left hlo two_pi_pos) (le_of_mul_le_mul_left hhi two_pi_pos))
  exact ⟨t₀, hsub ht₀, hval⟩

private lemma p2_prd {ψ : ℝ → ℝ} (hper : Periodic ψ (2 * π)) (t : ℝ) :
    ∃ s ∈ Icc 0 (2 * π), ψ t = ψ s := by
  set k := ⌊t / (2 * π)⌋
  have h1 := (le_div_iff₀ two_pi_pos).mp (Int.floor_le (t / (2 * π)))
  have h2 := (div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * π)))
  refine ⟨t - k * (2 * π), ⟨by linarith, by linarith⟩, ?_⟩
  conv_lhs => rw [show t = t - k * (2 * π) + k * (2 * π) by ring]
  exact hper.int_mul k _

private lemma p2_zoi {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hper : Periodic ψ (2 * π)) (hnn : ∀ t, 0 ≤ ψ t)
    (hint : ∫ t in 0..2 * π, ψ t = 0) (t : ℝ) : ψ t = 0 := by
  obtain ⟨s, hs, hts⟩ := p2_prd hper t
  rw [hts]
  by_contra hne
  have hpos : 0 < ψ s := lt_of_le_of_ne (hnn s) (Ne.symm hne)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.mp hψ s (ψ s / 2) (half_pos hpos)
  set a := max 0 (s - δ / 2)
  set b := min (2 * π) (s + δ / 2)
  have hab : a < b := max_lt (lt_min two_pi_pos (by linarith [hs.1, hδ]))
    (lt_min (by linarith [hs.2, hδ]) (by linarith [hδ]))
  have hge : ∀ u ∈ Icc a b, ψ s / 2 ≤ ψ u := fun u hu => by
    have h1 : s - δ / 2 ≤ u := le_trans (le_max_right _ _) hu.1
    have h2 : u ≤ s + δ / 2 := le_trans hu.2 (min_le_right _ _)
    have hc := hδc u (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    rw [Real.dist_eq] at hc
    linarith [(abs_lt.mp hc).1]
  have hi : ∀ x y : ℝ, IntervalIntegrable ψ volume x y := hψ.intervalIntegrable
  have hsplit : (∫ u in 0..2 * π, ψ u) =
      (∫ u in 0..a, ψ u) + (∫ u in a..b, ψ u) + ∫ u in b..2 * π, ψ u := by
    rw [integral_add_adjacent_intervals (hi 0 a) (hi a b),
      integral_add_adjacent_intervals (hi 0 b) (hi b (2 * π))]
  have hi1 := integral_nonneg (μ := volume) (le_max_left 0 (s - δ / 2)) fun u _ => hnn u
  have hi3 := integral_nonneg (μ := volume) (min_le_left (2 * π) (s + δ / 2)) (fun u _ => hnn u)
  have hi2 := integral_mono_on hab.le p2_ci (hi a b) hge
  rw [integral_const, smul_eq_mul] at hi2
  linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos)]

private lemma p2_dgb {r α R : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    (hR : 0 < R) {φ : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hφ : Continuous φ)
    (hper : ∀ t, φ (t + 2 * π) = φ t + 2 * π * (k : ℝ))
    (hcd : ∀ t h, h ∈ Ioc 0 π → 2 * R * |sin ((φ (t + h) - φ t) / 2)| ≤ (r * h) ^ α) :
    (k : ℝ) * π * R ^ 2 ≤ π * p2_R α ^ 2 * r ^ (2 * α) ∧
      (2 ≤ k → (k : ℝ) * π * R ^ 2 < π * p2_R α ^ 2 * r ^ (2 * α)) := by
  obtain ⟨hθ, hrt⟩ := p2_θs (lt_trans (by norm_num) hα₁) hα₂
  set θ := p2_θ α
  obtain ⟨hR₀, hRe, _⟩ := p2_rsp hθ hrt
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hkp : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le one_pos hk1
  set h := θ / (k : ℝ)
  have hhp : 0 < h := div_pos hθ.1 hkp
  have hint : (∫ t in 0..2 * π, (φ (t + h) - φ t)) = 2 * π * θ := by
    rw [p2_shi hφ hper h, mul_left_comm, div_mul_cancel₀ θ hkp.ne']
  obtain ⟨t₀, _, ht₀⟩ := p2_avg (by fun_prop) hint
  have hsin := p2_shp ⟨hθ.1, hθ.2.le⟩
  have hch := hcd t₀ h ⟨hhp, le_trans (div_le_self hθ.1.le hk1) hθ.2.le⟩
  rw [ht₀, abs_of_pos hsin] at hch
  have hR_le : R ≤ (k : ℝ) ^ (-α) * (p2_R α * r ^ α) := by
    refine ((le_div_iff₀ (mul_pos two_pos hsin)).mpr
      (show R * (2 * sin (θ / 2)) ≤ (r * h) ^ α by
        rw [mul_comm R, mul_right_comm]; exact hch)).trans_eq ?_
    rw [mul_rpow hr.le hhp.le, div_rpow hθ.1.le hkp.le, rpow_neg hkp.le, hRe]
    ring
  have hRsq : R ^ 2 ≤ (k : ℝ) ^ (-2 * α) * (p2_R α ^ 2 * r ^ (2 * α)) :=
    (pow_le_pow_left₀ hR.le hR_le 2).trans_eq (by
      rw [mul_pow, mul_pow, p2_rp2 hkp.le, p2_rp2 hr.le, show -2 * α = 2 * (-α) by ring])
  have hkpow : (k : ℝ) * (k : ℝ) ^ (-2 * α) = (k : ℝ) ^ (1 - 2 * α) := by
    rw [show 1 - 2 * α = (1 : ℝ) + (-2 * α) by ring, rpow_add hkp, rpow_one]
  have hal : (k : ℝ) * π * R ^ 2 ≤ (k : ℝ) ^ (1 - 2 * α) * (π * p2_R α ^ 2 * r ^ (2 * α)) :=
    (mul_le_mul_of_nonneg_left hRsq (mul_pos hkp pi_pos).le).trans_eq (by rw [← hkpow]; ring)
  have hApos : 0 < π * p2_R α ^ 2 * r ^ (2 * α) :=
    mul_pos (mul_pos pi_pos (sq_pos_of_pos hR₀)) (rpow_pos_of_pos hr _)
  refine ⟨hal.trans (mul_le_of_le_one_left hApos.le
    (rpow_le_one_of_one_le_of_nonpos hk1 (by linarith))), fun hk2 => ?_⟩
  have hk_gt : (1 : ℝ) < (k : ℝ) := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk2]
  exact lt_of_le_of_lt hal (mul_lt_of_lt_one_left hApos
    (rpow_lt_one_of_one_lt_of_neg hk_gt (by linarith)))

private lemma p2_lcd {r α R : ℝ} (hr : 0 < r) (hα₀ : 0 < α) (hR : 0 < R)
    {f : circleOfRadius r → p2_E} (hf : IsHolderCurve r α f)
    {c : p2_E} {φ : ℝ → ℝ}
    (hfl : ∀ t, f (circleMk hr.le t) = c + R • planeVec (cos (φ t)) (sin (φ t)))
    (t h : ℝ) (hh : h ∈ Ioc 0 π) :
    2 * R * |sin ((φ (t + h) - φ t) / 2)| ≤ (r * h) ^ α := by
  have hsh := (isHolderCurve_iff_shift hr hα₀ f).mp hf t h hh
  rw [hfl (t + h), hfl t, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hR.le, p2_chn] at hsh
  linarith

private lemma p2_cle {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α) (hα₂ : α < 1)
    {f : circleOfRadius r → p2_E}
    (hf : IsHolderCurve r α f) (hcirc : MapsIntoCircle r f) :
    enclosedArea r f ≤ π * p2_R α ^ 2 * r ^ (2 * α) ∧
      unsignedEnclosedArea r f ≤ π * p2_R α ^ 2 * r ^ (2 * α) := by
  have hα₀ : 0 < α := by linarith
  have hApos : 0 < π * p2_R α ^ 2 * r ^ (2 * α) :=
    mul_pos (mul_pos pi_pos (sq_pos_of_pos (p2_rp hα₀ hα₂))) (rpow_pos_of_pos hr _)
  obtain ⟨c, R, hR, hsub⟩ := hcirc
  rcases eq_or_lt_of_le hR with rfl | hRp
  · obtain ⟨he, hu⟩ := const_loop_areas hr c
      (fun x => sub_eq_zero.mp (norm_eq_zero.mp (hsub ⟨x, rfl⟩)))
    exact ⟨he.symm ▸ hApos.le, hu.symm ▸ hApos.le⟩
  · obtain ⟨φ, m, hφ, hper, hfl⟩ :=
      mapsIntoCircle_lift hr (holder_continuous hr hα₀ hf) hRp hsub
    obtain ⟨he, hu⟩ := circle_lift_areas hr hRp hφ hper hfl
    have hch := p2_lcd hr hα₀ hRp hf hfl
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · have hmneg : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      have hlt : (m : ℝ) * π * R ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hmneg pi_pos) (sq_pos_of_pos hRp)
      set k := m.natAbs
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hneg.ne)
      have hkm : (k : ℝ) = -(m : ℝ) := by exact_mod_cast (show (k : ℤ) = -m by omega)
      have hpn : ∀ t, (-φ) (t + 2 * π) = (-φ) t + 2 * π * (k : ℝ) :=
        fun t => by change -φ (t + 2 * π) = -φ t + _; rw [hper t, hkm]; ring
      have hcn : ∀ t h, h ∈ Ioc 0 π →
          2 * R * |sin (((-φ) (t + h) - (-φ) t) / 2)| ≤ (r * h) ^ α := fun t h hh => by
        rw [show ((-φ) (t + h) - (-φ) t) / 2 = -((φ (t + h) - φ t) / 2) from by
          change (-φ (t + h) - -φ t) / 2 = _; ring, sin_neg, abs_neg]
        exact hch t h hh
      rw [he, hu, abs_of_neg hmneg, ← hkm]
      exact ⟨(lt_trans hlt hApos).le, (p2_dgb hr hα₁ hα₂ hRp hk hφ.neg hpn hcn).1⟩
    · rw [he, hu, Int.cast_zero, abs_zero, zero_mul, zero_mul]
      exact ⟨hApos.le, hApos.le⟩
    · set k := m.natAbs
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hpos.ne')
      have hkm : (m : ℝ) = (k : ℝ) := by exact_mod_cast (show m = (k : ℤ) by omega)
      have hbd := (p2_dgb hr hα₁ hα₂ hRp hk hφ (fun t => by rw [hper t, hkm]) hch).1
      rw [he, hu, hkm, abs_of_nonneg (Nat.cast_nonneg k)]
      exact ⟨hbd, hbd⟩

private lemma p2_2pl {α θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hrt : (θ / 2) * cos (θ / 2) = α * sin (θ / 2))
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hper : ∀ t, φ (t + 2 * π) = φ t + 2 * π)
    (hψ : ∀ t, φ (t + θ) - φ t = θ)
    (hcd : ∀ t h, h ∈ Ioc 0 π → 2 * p2_R α * |sin ((φ (t + h) - φ t) / 2)| ≤ h ^ α) (t : ℝ) :
    φ t = t + φ 0 := by
  obtain ⟨hRp, hReq, _⟩ := p2_rsp hθ hrt
  have hsθ := p2_shp ⟨hθ.1, hθ.2.le⟩
  set g := fun s => φ s - s
  have hgc : Continuous g := hφ.sub continuous_id
  have hg2π : Periodic g (2 * π) := fun s => by dsimp [g]; rw [hper s]; ring
  have hgθ : Periodic g θ := fun s => by dsimp [g]; linarith [hψ s]
  suffices hgs : g t = g 0 by dsimp [g] at hgs; linarith
  by_contra hne
  have hI : (Icc (0 : ℝ) (2 * π)).Nonempty := ⟨0, le_rfl, two_pi_pos.le⟩
  obtain ⟨ta, hta, hminI⟩ := isCompact_Icc.exists_isMinOn hI hgc.continuousOn
  obtain ⟨tb, htb, hmaxI⟩ := isCompact_Icc.exists_isMaxOn hI hgc.continuousOn
  have hglob : ∀ s, g ta ≤ g s ∧ g s ≤ g tb := fun s => by
    obtain ⟨u, hu, hsu⟩ := p2_prd hg2π s
    exact ⟨hsu.symm ▸ hminI hu, hsu.symm ▸ hmaxI hu⟩
  have hgap : g ta < g tb := lt_of_le_of_ne (hglob tb).1
    (fun he => hne (by linarith [hglob t, hglob 0]))
  set t₁ := tb + 4 * π
  have ht₁ : ta < t₁ := by linarith [hta.2, htb.1, pi_pos]
  have hgt₁ : g t₁ = g tb := by
    rw [show t₁ = tb + (2 : ℤ) * (2 * π) by dsimp [t₁]; push_cast; ring, hg2π.int_mul 2]
  obtain ⟨m₀, hm₀_eq⟩ : ∃ m₀ : ℝ, m₀ = (g t₁ - g ta) / (2 * (t₁ - ta)) := ⟨_, rfl⟩
  have hm₀ : 0 < m₀ := hm₀_eq ▸ div_pos (by linarith) (by linarith)
  set E := {s : ℝ | s ∈ Icc ta t₁ ∧ g s - g ta ≤ m₀ * (s - ta)}
  have hEb : BddAbove E := ⟨t₁, fun _ hs => hs.1.2⟩
  have hEc : IsClosed E := isClosed_Icc.inter (isClosed_le (hgc.sub continuous_const)
    (continuous_const.mul (continuous_id.sub continuous_const)))
  set ts := sSup E
  have hts : ts ∈ E := hEc.csSup_mem ⟨ta, ⟨le_rfl, ht₁.le⟩, by simp⟩ hEb
  have hts_lt : ts < t₁ := lt_of_le_of_ne hts.1.2 (fun he => by
    have hle := hts.2
    rw [he, hm₀_eq, ← div_div, div_mul_cancel₀ _ (sub_pos.mpr ht₁).ne'] at hle
    linarith only [hle, hgap, hgt₁])
  clear hm₀_eq
  have hφcont : ContinuousAt (fun δ : ℝ => φ (ts + (θ + δ)) - φ ts) 0 :=
    Continuous.continuousAt (by fun_prop)
  obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp hφcont (π - θ) (sub_pos.mpr hθ.2)
  set δ₁ := min (t₁ - ts) (min (π - θ) η)
  have hδ₁ : 0 < δ₁ := lt_min (sub_pos.mpr hts_lt) (lt_min (sub_pos.mpr hθ.2) hη)
  set D := fun δ => 2 * p2_R α * sin ((θ + (1 + m₀) * δ) / 2) - (θ + δ) ^ α
  have hDn : ∀ δ ∈ Ioo 0 δ₁, D δ < 0 := fun δ hδ => by
    have hδ_t₁ : δ < t₁ - ts := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_π : δ < π - θ := lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_η : δ < η := lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hnotE : ts + δ ∉ E := fun hm => not_lt.mpr (le_csSup hEb hm) (by linarith [hδ.1])
    have hgt_m : m₀ * (ts + δ - ta) < g (ts + δ) - g ta :=
      lt_of_not_ge (fun hle => hnotE ⟨⟨by linarith [hts.1.1, hδ.1], by linarith⟩, hle⟩)
    have hφ_gt : θ + (1 + m₀) * δ < φ (ts + (θ + δ)) - φ ts := by
      have hrel : φ (ts + (θ + δ)) - φ ts = θ + δ + (g (ts + δ + θ) - g ts) := by
        dsimp [g]; rw [show ts + (θ + δ) = ts + δ + θ by ring]; ring
      rw [hrel, hgθ (ts + δ)]
      linarith [hts.2]
    have hc := hηc (show dist δ 0 < η by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ_η)
    rw [add_zero, hψ ts, Real.dist_eq] at hc
    have hφ_lt : φ (ts + (θ + δ)) - φ ts < π := by linarith [(abs_lt.mp hc).2]
    have hslt : sin ((θ + (1 + m₀) * δ) / 2) < sin ((φ (ts + (θ + δ)) - φ ts) / 2) :=
      sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [hθ.1, mul_pos (show 0 < 1 + m₀ by linarith) hδ.1, pi_pos])
        (by linarith) (by linarith)
    exact sub_neg.mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (lt_of_lt_of_le hslt (le_abs_self _)) (mul_pos two_pos hRp))
      (hcd ts (θ + δ) ⟨by linarith [hθ.1, hδ.1], by linarith⟩))
  have hD0 : D 0 = 0 := by
    simp only [D, mul_zero, add_zero]
    rw [hReq, show 2 * (θ ^ α / (2 * sin (θ / 2))) * sin (θ / 2) =
      θ ^ α / (2 * sin (θ / 2)) * (2 * sin (θ / 2)) by ring,
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsθ.ne'), sub_self]
  set d := m₀ * p2_R α * cos (θ / 2)
  have hdp : 0 < d := mul_pos (mul_pos hm₀ hRp)
    (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩)
  have hDd : HasDerivAt D d 0 := by
    have hlin : HasDerivAt (fun δ : ℝ => (θ + (1 + m₀) * δ) / 2) ((1 + m₀) / 2) 0 :=
      ((((hasDerivAt_id' 0).const_mul (1 + m₀)).const_add θ).div_const 2).congr_deriv (by ring)
    have ht1 := hlin.sin.const_mul (2 * p2_R α)
    have ht2 := (Real.hasDerivAt_rpow_const (x := θ + 0) (p := α)
      (Or.inl (by linarith [hθ.1]))).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add θ)
    refine (ht1.sub ht2).congr_deriv ?_
    simp only [mul_zero, add_zero, mul_one]
    have hrel : p2_R α * cos (θ / 2) = α * θ ^ (α - 1) := by
      rw [hReq, rpow_sub_one hθ.1.ne', div_mul_eq_mul_div, ← mul_div_assoc,
        div_eq_div_iff (mul_ne_zero two_ne_zero hsθ.ne') hθ.1.ne']
      linear_combination 2 * θ ^ α * hrt
    linear_combination hrel
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hDd).mono_left
    (nhdsWithin_mono 0 (fun _ (hx : 0 < _) => hx.ne'))
  obtain ⟨δ, hδpos, hδmem⟩ := @Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot le_rfl)
    ((hslope.eventually (Ioi_mem_nhds hdp)).and (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ₁)))
  rw [zero_add, hD0, sub_zero] at hδpos
  have hDδ : 0 < D δ := by
    have hm := mul_pos hδmem.1 hδpos
    rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδmem.1.ne', one_mul] at hm
  exact (lt_irrefl (0 : ℝ)) (lt_trans hDδ (hDn δ hδmem))

private lemma p2_ceq {r α : ℝ} (hr : 0 < r) (hα₁ : 1 / 2 < α)
    (hα₂ : α < 1) {f : circleOfRadius r → p2_E}
    (hf : IsHolderCurve r α f) (hcirc : MapsIntoCircle r f)
    (heq : enclosedArea r f = π * p2_R α ^ 2 * r ^ (2 * α)) :
    ∃ c : p2_E, IsUniformCircleParam r c (p2_R α * r ^ α) f := by
  have hα₀ : 0 < α := by linarith
  obtain ⟨hθ, hrt⟩ := p2_θs hα₀ hα₂
  set θ := p2_θ α
  obtain ⟨hR₀, hRe, _⟩ := p2_rsp hθ hrt
  have hrp : 0 < r ^ α := rpow_pos_of_pos hr α
  have hApos : 0 < π * p2_R α ^ 2 * r ^ (2 * α) :=
    mul_pos (mul_pos pi_pos (sq_pos_of_pos hR₀)) (rpow_pos_of_pos hr _)
  obtain ⟨c, R, hR, hsub⟩ := hcirc
  have hRp : 0 < R := lt_of_le_of_ne hR (fun h0 => hApos.ne (by
    rw [(const_loop_areas hr c (fun x => sub_eq_zero.mp (norm_eq_zero.mp
      (h0 ▸ hsub ⟨x, rfl⟩)))).1] at heq; exact heq))
  obtain ⟨φ, m, hφ, hper, hfl⟩ := mapsIntoCircle_lift hr (holder_continuous hr hα₀ hf) hRp hsub
  have harea := (circle_lift_areas hr hRp hφ hper hfl).1
  have hm_pos : 0 < m := Int.cast_pos.mp (pos_of_mul_pos_left
    (show 0 < (m : ℝ) * (π * R ^ 2) by linarith)
    (mul_pos pi_pos (sq_pos_of_pos hRp)).le)
  have hch := p2_lcd hr hα₀ hRp hf hfl
  set k := m.natAbs
  have hkm : (m : ℝ) = (k : ℝ) := by exact_mod_cast (show m = (k : ℤ) by omega)
  have hm1 : m = 1 := by
    by_contra hne1
    have hlt := (p2_dgb hr hα₁ hα₂ hRp (k := k) (by omega) hφ
      (fun t => by rw [hper t, hkm]) hch).2 (by omega)
    rw [← hkm, ← harea, heq] at hlt; exact lt_irrefl _ hlt
  have hper1 : ∀ t, φ (t + 2 * π) = φ t + 2 * π := fun t => by
    simpa [hm1] using hper t
  have hReq : R = p2_R α * r ^ α := by
    rw [harea, hm1, Int.cast_one, one_mul] at heq
    refine (sq_eq_sq₀ hRp.le (mul_pos hR₀ hrp).le).mp (mul_left_cancel₀ pi_pos.ne' ?_)
    rw [mul_pow, p2_rp2 hr.le]; linarith
  have hcu : ∀ t h, h ∈ Ioc 0 π →
      2 * p2_R α * |sin ((φ (t + h) - φ t) / 2)| ≤ h ^ α := fun t h hh => by
    have hc := hch t h hh
    rw [hReq, mul_rpow hr.le hh.1.le] at hc
    exact le_of_mul_le_mul_left (a := r ^ α) (by linarith) hrp
  set ψ := fun t => φ (t + θ) - φ t
  have hψc : Continuous ψ := by fun_prop
  have hψp : Periodic ψ (2 * π) := fun t => by
    dsimp [ψ]; rw [show t + 2 * π + θ = t + θ + 2 * π by ring, hper1, hper1]; ring
  have hψi : (∫ t in 0..2 * π, ψ t) = 2 * π * θ := by
    rw [p2_shi hφ hper1 θ, mul_comm]
  obtain ⟨t₀, _, ht₀⟩ := p2_avg hψc hψi
  have hsθ := p2_shp ⟨hθ.1, hθ.2.le⟩
  have hsb : ∀ t, |sin (ψ t / 2)| ≤ sin (θ / 2) := fun t => by
    have hc := hcu t θ ⟨hθ.1, hθ.2.le⟩
    rw [show θ ^ α = p2_R α * (2 * sin (θ / 2)) from
      ((eq_div_iff (mul_ne_zero two_ne_zero hsθ.ne')).mp hRe).symm] at hc
    exact le_of_mul_le_mul_left (a := 2 * p2_R α) (by linarith) (mul_pos two_pos hR₀)
  have hψl : ∀ t, ψ t ≤ θ := fun t₁ => by
    by_contra hnot
    rcases le_or_gt (ψ t₁) π with hleπ | hgtπ
    · have hslt : sin (θ / 2) < sin (ψ t₁ / 2) := sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [hθ.1, pi_pos]) (by linarith) (by linarith)
      exact (lt_irrefl _) (lt_of_lt_of_le hslt ((le_abs_self _).trans (hsb t₁)))
    · obtain ⟨t₂, _, ht₂⟩ := intermediate_value_uIcc hψc.continuousOn
        (show π ∈ uIcc (ψ t₀) (ψ t₁) from mem_uIcc_of_le (by linarith [ht₀, hθ.2]) hgtπ.le)
      have hbd2 := hsb t₂
      rw [ht₂, sin_pi_div_two, abs_one] at hbd2
      have hslt : sin (θ / 2) < 1 := sin_pi_div_two ▸
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, pi_pos]) le_rfl (by linarith [hθ.2])
      exact (lt_irrefl _) (lt_of_le_of_lt hbd2 hslt)
  have hdi : (∫ t in 0..2 * π, (θ - ψ t)) = 0 := by
    rw [integral_sub p2_ci (p2_ii hψc), integral_const, sub_zero, smul_eq_mul, hψi, sub_self]
  have hψe : ∀ t, φ (t + θ) - φ t = θ := fun t => (sub_eq_zero.mp
    (p2_zoi (continuous_const.sub hψc)
      (fun s => by dsimp; rw [hψp s]) (fun s => sub_nonneg.mpr (hψl s)) hdi t)).symm
  have hφl := p2_2pl hθ hrt hφ hper1 hψe hcu
  refine ⟨c, φ 0, fun t x hx => ?_⟩
  rw [show x = circleMk hr.le t from Subtype.ext hx, hfl t, hReq, hφl t]

/-- Complete solution and unconditional equality rigidity of the circle-constrained planar Hölder
isoperimetric subproblem for every `α ∈ (1 / 2, 1)`. -/
theorem holder_circle_subproblem {α : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1) :
    (∃! θ : ℝ, θ ∈ Set.Ioo 0 Real.pi ∧ (θ / 2) * Real.cos (θ / 2) = α * Real.sin (θ / 2)) ∧
      (∀ θ ∈ Set.Ioo 0 Real.pi, (θ / 2) * Real.cos (θ / 2) = α * Real.sin (θ / 2) →
        0 < optimalCircleRadius α ∧ optimalCircleRadius α = θ ^ α / (2 * Real.sin (θ / 2)) ∧
          ∀ φ ∈ Set.Ioc 0 Real.pi, φ ≠ θ →
            optimalCircleRadius α < φ ^ α / (2 * Real.sin (φ / 2))) ∧
      (∀ (r : ℝ), 0 < r → ∀ (c : EuclideanSpace ℝ (Fin 2)),
        ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
          IsHolderCurve r α f ∧ MapsOntoCircle r f ∧
            IsUniformCircleParam r c (optimalCircleRadius α * r ^ α) f ∧
            enclosedArea r f = Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ∧
            unsignedEnclosedArea r f = Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α)) ∧
      (∀ (r : ℝ), 0 < r → ∀ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
        IsHolderCurve r α f → MapsIntoCircle r f →
          enclosedArea r f ≤ Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ∧
            unsignedEnclosedArea r f ≤ Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α)) ∧
      (∀ (r : ℝ), 0 < r → ∀ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
        IsHolderCurve r α f → MapsIntoCircle r f →
          (enclosedArea r f = Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ↔
            ∃ c : EuclideanSpace ℝ (Fin 2),
              IsUniformCircleParam r c (optimalCircleRadius α * r ^ α) f)) := by
  have hα₀ : 0 < α := by linarith
  refine ⟨p2_θu hα₀ hα₂, fun _ hθ hr => p2_rsp hθ hr,
    fun r hr c => ?_, fun _ hr _ hf hc => p2_cle hr hα₁ hα₂ hf hc,
    fun _ hr _ hf hc => ⟨p2_ceq hr hα₁ hα₂ hf hc, fun ⟨_, hu⟩ => (p2_upr hr hα₀ hα₂ hu).2.2.1⟩⟩
  set F : ℝ → p2_E := fun t => c + (p2_R α * r ^ α) • planeVec (cos t) (sin t)
  have hFper : Periodic F (2 * π) := fun t => by dsimp only [F]; rw [cos_add_two_pi, sin_add_two_pi]
  have hunif : IsUniformCircleParam r c (p2_R α * r ^ α) (loopToCircle r F) :=
    ⟨0, fun t x hx => by
      rw [show x = circleMk hr.le t from Subtype.ext hx, add_zero]
      exact loopToCircle_circleMk hr hFper t⟩
  obtain ⟨hh, ho, he, hu⟩ := p2_upr hr hα₀ hα₂ hunif
  exact ⟨loopToCircle r F, hh, ho, hunif, he, hu⟩

private lemma p2_θ0 : Tendsto p2_θ (nhdsWithin 1 (Iio 1)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min (ε / 2) (π / 4)
  have hδ : δ ∈ Ioc 0 (π / 2) := ⟨lt_min (half_pos hε) (by linarith [pi_pos]),
      le_trans (min_le_right _ _) (by linarith [pi_pos])⟩
  refine mem_of_superset (p2_in1 (max_lt one_pos (p2_κ1 hδ))) (fun α hα => ?_)
  have hα₀ : 0 < α := lt_of_le_of_lt (le_max_left _ _) hα.1
  have hα_gt : p2_κ δ < α := lt_of_le_of_lt (le_max_right _ _) hα.1
  have hθ := (p2_θs hα₀ hα.2).1
  have hlt_δ : p2_θ α / 2 < δ := lt_of_not_ge (fun hle => not_le_of_gt hα_gt
    (p2_θk hα₀ hα.2 ▸ p2_κa.antitoneOn hδ ⟨half_pos hθ.1, by linarith [hθ.2]⟩ hle))
  change dist (p2_θ α) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
  linarith [show δ ≤ ε / 2 from min_le_left _ _]

private lemma p2_tr1 : Tendsto p2_R (nhdsWithin 1 (Iio 1)) (nhds 1) := by
  have hhalf : Tendsto (fun α : ℝ => p2_θ α / 2)
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by simpa using p2_θ0.div_const 2
  have hIoo := p2_in1 (one_pos (α := ℝ))
  have hhn : Tendsto (fun α : ℝ => p2_θ α / 2) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 ({0}ᶜ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhalf
      (mem_of_superset hIoo (fun _ hα => (half_pos (p2_θs hα.1 hα.2).1.1).ne'))
  have hsinc : Tendsto (fun u : ℝ => u / sin u) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
    simp only [zero_add, sin_zero, sub_zero, cos_zero] at hd
    exact (inv_one (G := ℝ) ▸ hd.inv₀ one_ne_zero).congr
      (fun u => by rw [smul_eq_mul, mul_inv_rev, inv_inv, mul_comm, div_eq_mul_inv])
  have hbd : ∀ᶠ α in nhdsWithin (1 : ℝ) (Iio 1), 0 ≤ log (p2_θ α) * (α - 1) ∧
        log (p2_θ α) * (α - 1) ≤ p2_θ α / 2 := by
    refine ((p2_θ0.eventually (Iio_mem_nhds one_pos)).and hIoo).mono ?_
    rintro α ⟨hlt1, hα⟩
    set θ := p2_θ α
    have hθ := (p2_θs hα.1 hα.2).1
    have hu : θ / 2 ∈ Ioc 0 (π / 2) := ⟨half_pos hθ.1, by linarith [hθ.2]⟩
    have hsp := p2_shp ⟨hθ.1, hθ.2.le⟩
    have hcg : (1 / 2 : ℝ) < cos (θ / 2) := cos_pi_div_three ▸
      cos_lt_cos_of_nonneg_of_le_pi hu.1.le (by linarith [pi_pos]) (by linarith [hlt1, p2_π3])
    obtain ⟨hsb1, hsb2⟩ := p2_ssb hu
    have hsg : θ / 4 < sin (θ / 2) := by nlinarith [hu.1]
    have h1mα : 1 - α < θ ^ 2 / 2 := by
      rw [← p2_θk hα.1 hα.2, p2_κ, one_sub_div hsp.ne', div_lt_iff₀ hsp]
      nlinarith [mul_le_mul_of_nonneg_left hsg.le (show 0 ≤ θ ^ 2 / 2 by positivity)]
    have hln : 0 ≤ log (θ⁻¹) := log_nonneg ((one_le_inv₀ hθ.1).mpr hlt1.le)
    have hll : log (θ⁻¹) ≤ θ⁻¹ := by
      linarith [log_le_sub_one_of_pos (inv_pos.mpr hθ.1)]
    rw [show log θ * (α - 1) = (1 - α) * log (θ⁻¹) by rw [log_inv]; ring]
    refine ⟨mul_nonneg (sub_pos.mpr hα.2).le hln,
      (mul_le_mul h1mα.le hll hln (by positivity)).trans_eq ?_⟩
    field_simp [hθ.1.ne']
  have hea := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
    (hbd.mono (fun _ h => h.1)) (hbd.mono (fun _ h => h.2))
  have hexp : Tendsto (fun α : ℝ => Real.exp (log (p2_θ α) * (α - 1)))
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hea
  have hfac1 : Tendsto (fun α : ℝ => p2_θ α ^ (α - 1)) (nhdsWithin 1 (Iio 1)) (nhds 1) :=
    hexp.congr' (mem_of_superset hIoo (fun α hα =>
        (rpow_def_of_pos (p2_θs hα.1 hα.2).1.1 (α - 1)).symm))
  refine ((by simpa using hfac1.mul (hsinc.comp hhn) : Tendsto (fun α : ℝ =>
      p2_θ α ^ (α - 1) * ((p2_θ α / 2) / sin (p2_θ α / 2))) _ _)).congr'
    (mem_of_superset hIoo (fun α hα => ?_))
  obtain ⟨hθ, hrt⟩ := p2_θs hα.1 hα.2
  change p2_θ α ^ (α - 1) * ((p2_θ α / 2) / sin (p2_θ α / 2)) = p2_R α
  rw [(p2_rsp hθ hrt).2.1, rpow_sub_one hθ.1.ne']
  field_simp [hθ.1.ne']

/-- Exact unimodality, closed-form peak at `α₀ = (1 / 2) cot(1 / 2)`, value at `π / 4`, and limit
`π` as `α → 1⁻` of the optimal unit-scale circle area `α ↦ π * optimalCircleRadius α ^ 2`. -/
theorem optimal_circle_area_unimodal :
    let α₀ : ℝ := (1 / 2) * (Real.cos (1 / 2) / Real.sin (1 / 2))
    α₀ ∈ Set.Ioo (1 / 2) 1 ∧
      StrictMonoOn (fun α => Real.pi * optimalCircleRadius α ^ 2) (Set.Ioc (1 / 2) α₀) ∧
      StrictAntiOn (fun α => Real.pi * optimalCircleRadius α ^ 2) (Set.Ico α₀ 1) ∧
      Real.pi * optimalCircleRadius α₀ ^ 2 = Real.pi / (4 * Real.sin (1 / 2) ^ 2) ∧
      Real.pi < Real.pi * optimalCircleRadius α₀ ^ 2 ∧
      Real.pi * optimalCircleRadius (Real.pi / 4) ^ 2 =
        Real.pi * ((Real.pi / 2) ^ (Real.pi / 4) / Real.sqrt 2) ^ 2 ∧
      Filter.Tendsto (fun α => Real.pi * optimalCircleRadius α ^ 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhds Real.pi) := by
  intro α₀
  have hpi3 := p2_π3
  have hhm : (1 / 2 : ℝ) ∈ Ioc 0 (π / 2) := ⟨by norm_num, by linarith⟩
  have hsh : 0 < sin (1 / 2) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hk_α₀ : p2_κ (1 / 2) = α₀ := by dsimp [p2_κ, α₀]; ring
  have h₀l : α₀ < 1 := hk_α₀ ▸ p2_κ1 hhm
  have h₀g : 1 / 2 < α₀ := by
    have hs := sin_lt_sin_of_lt_of_le_pi_div_two (x := 1 / 2) (y := π / 4)
      (by linarith) (by linarith) (by linarith)
    have hc := cos_lt_cos_of_nonneg_of_le_pi (x := 1 / 2) (y := π / 4)
      (by norm_num) (by linarith) (by linarith)
    rw [sin_pi_div_four] at hs
    rw [cos_pi_div_four] at hc
    have hdiv : 1 < cos (1 / 2) / sin (1 / 2) := (one_lt_div hsh).mpr (by linarith)
    dsimp [α₀]; linarith
  have hmono : StrictMonoOn (fun α => π * p2_R α ^ 2)
      (Ioc (1 / 2) α₀) := fun α₁ hα₁ α₂ hα₂ hlt => by
    have ⟨h10, h11⟩ : 0 < α₁ ∧ α₁ < 1 := ⟨by linarith [hα₁.1], lt_of_le_of_lt hα₁.2 h₀l⟩
    have ⟨h20, h21⟩ : 0 < α₂ ∧ α₂ < 1 := ⟨by linarith [hα₂.1], lt_of_le_of_lt hα₂.2 h₀l⟩
    obtain ⟨hθ₁, hr₁⟩ := p2_θs h10 h11
    obtain ⟨hθ₂, hr₂⟩ := p2_θs h20 h21
    obtain ⟨hR₁_pos, _, hR₁_lt⟩ := p2_rsp hθ₁ hr₁
    have hθ₂_ge : 1 ≤ p2_θ α₂ := le_of_not_gt (fun hlt1 => not_lt_of_ge hα₂.2 (by
      rw [← hk_α₀, ← p2_θk h20 h21]
      exact p2_κa ⟨half_pos hθ₂.1, by linarith [hθ₂.2]⟩ hhm (by linarith)))
    have hne : p2_θ α₂ ≠ p2_θ α₁ := fun he => hlt.ne (by
      have hk := congrArg (fun x => p2_κ (x / 2)) he
      rwa [p2_θk h20 h21, p2_θk h10 h11, eq_comm] at hk)
    have hRlt : p2_R α₁ < p2_R α₂ := lt_of_lt_of_le (hR₁_lt _ ⟨hθ₂.1, hθ₂.2.le⟩ hne)
        ((div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hθ₂_ge hlt.le)
          (mul_pos two_pos (p2_shp ⟨hθ₂.1, hθ₂.2.le⟩)).le).trans_eq
          (p2_rsp hθ₂ hr₂).2.1.symm)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hRlt hR₁_pos.le two_ne_zero) pi_pos
  have hanti : StrictAntiOn (fun α => π * p2_R α ^ 2) (Ico α₀ 1) := fun α₁ hα₁ α₂ hα₂ hlt => by
    have ⟨h10, h20⟩ : 0 < α₁ ∧ 0 < α₂ := ⟨by linarith [hα₁.1], by linarith [hα₂.1]⟩
    obtain ⟨hθ₁, hr₁⟩ := p2_θs h10 hα₁.2
    obtain ⟨hθ₂, hr₂⟩ := p2_θs h20 hα₂.2
    obtain ⟨hR₂_pos, _, hR₂_lt⟩ := p2_rsp hθ₂ hr₂
    have hθ₁_le : p2_θ α₁ ≤ 1 := le_of_not_gt (fun hgt1 => not_lt_of_ge hα₁.1 (by
      rw [← hk_α₀, ← p2_θk h10 hα₁.2]
      exact p2_κa hhm ⟨half_pos hθ₁.1, by linarith [hθ₁.2]⟩ (by linarith)))
    have hne : p2_θ α₁ ≠ p2_θ α₂ := fun he => hlt.ne (by
      have hk := congrArg (fun x => p2_κ (x / 2)) he
      rwa [p2_θk h10 hα₁.2, p2_θk h20 hα₂.2] at hk)
    have hRlt : p2_R α₂ < p2_R α₁ := lt_of_lt_of_le (hR₂_lt _ ⟨hθ₁.1, hθ₁.2.le⟩ hne)
        ((div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_ge hθ₁.1 hθ₁_le hlt.le)
          (mul_pos two_pos (p2_shp ⟨hθ₁.1, hθ₁.2.le⟩)).le).trans_eq
          (p2_rsp hθ₁ hr₁).2.1.symm)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hRlt hR₂_pos.le two_ne_zero) pi_pos
  have hpeak : π * p2_R α₀ ^ 2 = π / (4 * sin (1 / 2) ^ 2) := by
    rw [(p2_rsp (θ := 1) ⟨one_pos, by linarith⟩ ((div_eq_iff hsh.ne').mp hk_α₀)).2.1, one_rpow]
    ring
  have hgt_pi : π < π * p2_R α₀ ^ 2 := by
    rw [hpeak, lt_div_iff₀ (by positivity)]
    have hs : sin (1 / 2) < 1 / 2 := sin_lt (by norm_num)
    exact mul_lt_of_lt_one_right pi_pos (by nlinarith)
  have hpi4 : π * p2_R (π / 4) ^ 2 = π * ((π / 2) ^ (π / 4) / sqrt 2) ^ 2 := by
    have hhalf : π / 2 / 2 = π / 4 := by ring
    have hReq := (p2_rsp (α := π / 4) (θ := π / 2) ⟨by linarith, by linarith⟩
      (by rw [hhalf, cos_pi_div_four, sin_pi_div_four])).2.1
    rw [hReq, hhalf, sin_pi_div_four, show 2 * (sqrt 2 / 2) = sqrt 2 by ring]
  exact ⟨⟨h₀g, h₀l⟩, hmono, hanti, hpeak, hgt_pi, hpi4, by simpa using (p2_tr1.pow 2).const_mul π⟩

private noncomputable abbrev p2_eI (x : ℝ) : ℂ := Complex.exp (I * (x : ℂ))

private lemma p2_eis (a b : ℝ) : ‖p2_eI a - p2_eI b‖ = 2 * |sin ((a - b) / 2)| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  dsimp only [p2_eI]
  rw [Complex.sq_norm, Complex.normSq_apply, mul_comm I, mul_comm I (b : ℂ)]
  simp only [Complex.sub_re, Complex.sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rw [mul_pow, sq_abs]
  linear_combination cos_sq_add_sin_sq a + cos_sq_add_sin_sq b +
    2 * cos_sub a b - 2 * p2_sh2 (a - b)

private lemma p2_slr {α u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hu : 0 < u) :
    2 * |sin (u / 2)| ≤ 2 * u ^ α := by
  rcases le_or_gt u 1 with hle | hgt
  · have hs := Real.abs_sin_le_abs (x := u / 2)
    rw [abs_of_pos (half_pos hu)] at hs
    have h2 : u ≤ u ^ α := by simpa using rpow_le_rpow_of_exponent_ge hu hle hα₁.le
    linarith [rpow_pos_of_pos hu α]
  · linarith [Real.abs_sin_le_one (u / 2), one_le_rpow hgt.le hα₀.le]

private lemma p2_deI (c t : ℝ) : HasDerivAt (fun s : ℝ => p2_eI (c * s))
      (I * (c : ℂ) * p2_eI (c * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  have h2 : HasDerivAt (fun s : ℝ => I * ((c * s : ℝ) : ℂ)) (I * (c : ℂ)) t :=
    (((Complex.ofRealCLM.hasDerivAt (x := c * t)).scomp t h1).const_mul I).congr_deriv
      (by rw [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one])
  exact h2.cexp.congr_deriv (mul_comm _ _)

private lemma p2_eim (A B : ℝ) (n : ℕ) (t : ℝ) : (starRingEnd ℂ
        ((A : ℂ) * p2_eI t + (B : ℂ) * p2_eI (n * t)) *
      ((A : ℂ) * (I * p2_eI t) + (B : ℂ) * (I * (n : ℂ) * p2_eI (n * t)))).im =
      A ^ 2 + (n : ℝ) * B ^ 2 + ((n : ℝ) + 1) * A * B * cos (((n : ℝ) - 1) * t) := by
  have hconj : ∀ θ, starRingEnd ℂ (p2_eI θ) =
      Complex.exp (-I * (θ : ℂ)) := fun θ => by dsimp only [p2_eI]; rw [← Complex.exp_conj]; simp
  set e1 := p2_eI t
  set en := p2_eI (n * t)
  have he11 : starRingEnd ℂ e1 * e1 = 1 := by
    rw [hconj t, ← Complex.exp_add, show -I * t + I * t = 0 by ring, Complex.exp_zero]
  have henn : starRingEnd ℂ en * en = 1 := by
    rw [hconj, ← Complex.exp_add, show -I * ↑(↑n * t) + I * ↑(↑n * t) = 0 by ring,
      Complex.exp_zero]
  set ω := ((n : ℝ) - 1) * t
  have he1n : starRingEnd ℂ e1 * en = Complex.exp ((ω : ℂ) * I) := by
    rw [hconj t, ← Complex.exp_add]; congr 1; dsimp [ω]; push_cast; ring
  have hen1 : starRingEnd ℂ en * e1 = Complex.exp (((-ω : ℝ) : ℂ) * I) := by
    rw [hconj, ← Complex.exp_add]; congr 1; dsimp [ω]; push_cast; ring
  have hexp : starRingEnd ℂ ((A : ℂ) * e1 + (B : ℂ) * en) *
      ((A : ℂ) * (I * e1) + (B : ℂ) * (I * (n : ℂ) * en)) =
      I * (((A ^ 2 + (n : ℝ) * B ^ 2 : ℝ) : ℂ) +
        ((A * B * (n : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ e1 * en) +
        ((A * B : ℝ) : ℂ) * (starRingEnd ℂ en * e1)) := by
    simp only [map_add, map_mul, conj_ofReal]
    push_cast
    linear_combination I * (A : ℂ) ^ 2 * he11 + I * (n : ℂ) * (B : ℂ) ^ 2 * henn
  rw [hexp, he1n, hen1]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.add_re, Complex.mul_re, ofReal_re, ofReal_im, sub_zero,
    exp_ofReal_mul_I_re, cos_neg]
  ring

private lemma p2_epu {α : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1) : ∃ g₁ : circleOfRadius 1 → p2_E,
      IsHolderCurve 1 α g₁ ∧ π * p2_R α ^ 2 < enclosedArea 1 g₁ := by
  have ⟨hα₀, h1mα⟩ : 0 < α ∧ 0 < 1 - α := ⟨by linarith, sub_pos.mpr hα₂⟩
  set R₀ := p2_R α
  have hRp : 0 < R₀ := p2_rp hα₀ hα₂
  set h₀ := min 1 ((1 / (2 * R₀)) ^ (1 / (1 - α)))
  have hh₀ : 0 < h₀ := lt_min one_pos (rpow_pos_of_pos (by positivity) _)
  have hh₀p : 0 < h₀ ^ α := rpow_pos_of_pos hh₀ α
  have hh₀s : R₀ * h₀ ^ (1 - α) ≤ 1 / 2 := by
    have hle := rpow_le_rpow hh₀.le (min_le_right 1 _) h1mα.le
    rw [← rpow_mul (by positivity), one_div_mul_cancel h1mα.ne', rpow_one] at hle
    exact (mul_le_mul_of_nonneg_left hle hRp.le).trans_eq (by field_simp [hRp.ne'])
  set M := 16 * (R₀ ^ 2 / h₀ ^ α) + 1
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (max (1 / h₀) (M ^ (1 / (1 - α)))))
  rw [max_lt_iff, max_lt_iff] at hn
  have hnp : (0 : ℝ) < n := by linarith [hn.1]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at hnp
  set ε := (1 / 4) * (n : ℝ) ^ (-α)
  set δ := 2 * ε / h₀ ^ α
  have hε : 0 < ε := mul_pos (by norm_num) (rpow_pos_of_pos hnp _)
  have hδ : 0 < δ := div_pos (by positivity) hh₀p
  have hδl : δ < 1 / 2 := by
    have h1 := rpow_lt_rpow (by positivity) hn.2.1 hα₀
    rw [div_rpow zero_le_one hh₀.le, one_rpow] at h1
    have h2 : (n : ℝ) ^ (-α) < h₀ ^ α := by
      rw [rpow_neg hnp.le]; simpa using inv_strictAnti₀ (by positivity) h1
    rw [show δ = (1 / 2) * ((n : ℝ) ^ (-α) / h₀ ^ α) by dsimp [δ, ε]; ring]
    linarith [(div_lt_one hh₀p).mpr h2]
  set A := (1 - δ) * R₀
  have hA : 0 < A := mul_pos (by linarith) hRp
  set F := fun t => (A : ℂ) * p2_eI t + (ε : ℂ) * p2_eI (n * t)
  have hFper : Periodic F (2 * π) := fun t => by
    dsimp only [F, p2_eI]
    rw [show I * ((t + 2 * π : ℝ) : ℂ) = I * t + (2 * π : ℂ) * I by push_cast; ring,
      show I * ((n * (t + 2 * π) : ℝ) : ℂ) =
          I * ((n * t : ℝ) : ℂ) + (n : ℂ) * ((2 * π : ℂ) * I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      one_pow, mul_one, mul_one]
  set g₁ : circleOfRadius 1 → p2_E := complexLoopToCircle 1 F
  have hhold : IsHolderCurve 1 α g₁ := by
    rw [isHolderCurve_iff_shift one_pos hα₀ g₁]
    intro t h hh
    rw [one_mul, ← toComplexVec_norm, toComplexVec_sub,
      complexLoopToCircle_circleMk one_pos hFper (t + h),
      complexLoopToCircle_circleMk one_pos hFper t]
    have htri : ‖F (t + h) - F t‖ ≤
        A * (2 * |sin (h / 2)|) + ε * (2 * |sin (((n : ℝ) * h) / 2)|) := by
      rw [show F (t + h) - F t = (A : ℂ) * (p2_eI (t + h) - p2_eI t) +
          (ε : ℂ) * (p2_eI (n * (t + h)) - p2_eI (n * t)) by dsimp [F]; ring]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA.le,
        Real.norm_of_nonneg hε.le, p2_eis, p2_eis,
        show (t + h - t) / 2 = h / 2 by ring,
        show ((n : ℝ) * (t + h) - (n : ℝ) * t) / 2 = ((n : ℝ) * h) / 2 by ring]
    refine htri.trans ?_
    rcases lt_or_ge h h₀ with hlt | hge
    · have hs := Real.abs_sin_le_abs (x := h / 2)
      rw [abs_of_pos (half_pos hh.1)] at hs
      have ht1 : A * (2 * |sin (h / 2)|) ≤ (1 / 2) * h ^ α :=
        calc A * (2 * |sin (h / 2)|)
            ≤ R₀ * h := mul_le_mul (mul_le_of_le_one_left hRp.le (by linarith))
                (by linarith) (by positivity) hRp.le
          _ = R₀ * h ^ (1 - α) * h ^ α := by
                rw [mul_assoc, ← rpow_add hh.1, sub_add_cancel, rpow_one]
          _ ≤ (1 / 2) * h ^ α := mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_left (rpow_le_rpow hh.1.le hlt.le h1mα.le)
                  hRp.le).trans hh₀s) (rpow_nonneg hh.1.le α)
      have ht2 : ε * (2 * |sin (((n : ℝ) * h) / 2)|) ≤ (1 / 2) * h ^ α :=
        (mul_le_mul_of_nonneg_left (p2_slr hα₀ hα₂ (mul_pos hnp hh.1)) hε.le).trans_eq (by
            dsimp [ε]
            rw [mul_rpow hnp.le hh.1.le,
              show (1 / 4 : ℝ) * (n : ℝ) ^ (-α) * (2 * ((n : ℝ) ^ α * h ^ α)) =
                (1 / 2) * ((n : ℝ) ^ (-α) * (n : ℝ) ^ α) * h ^ α by ring,
              ← rpow_add hnp, neg_add_cancel, rpow_zero, mul_one])
      linarith
    · have hsin := p2_shp hh
      have hRbd : R₀ * (2 * |sin (h / 2)|) ≤ h ^ α := by
        rw [abs_of_pos hsin]
        exact (le_div_iff₀ (mul_pos two_pos hsin)).mp (p2_rl hα₀ hα₂ hh)
      have ht1 : A * (2 * |sin (h / 2)|) ≤ (1 - δ) * h ^ α := by
        rw [show A * (2 * |sin (h / 2)|) = (1 - δ) * (R₀ * (2 * |sin (h / 2)|)) by
          dsimp [A]; ring]
        exact mul_le_mul_of_nonneg_left hRbd (by linarith)
      have hδh : 2 * ε ≤ δ * h ^ α := by
        have hm := mul_le_mul_of_nonneg_left (rpow_le_rpow hh₀.le hge hα₀.le) hδ.le
        rwa [div_mul_cancel₀ (2 * ε) hh₀p.ne'] at hm
      linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (((n : ℝ) * h) / 2))
        (mul_pos two_pos hε).le]
  set F' := fun t => (A : ℂ) * (I * p2_eI t) + (ε : ℂ) * (I * (n : ℂ) * p2_eI (n * t))
  have hFd : ∀ t, HasDerivAt F (F' t) t := fun t => ((by simpa using p2_deI 1 t :
      HasDerivAt (fun s : ℝ => p2_eI s) _ t).const_mul (A : ℂ)).add
    ((p2_deI (n : ℝ) t).const_mul (ε : ℂ))
  have harea : enclosedArea 1 g₁ = π * (A ^ 2 + (n : ℝ) * ε ^ 2) := by
    rw [c1_loop_enclosedArea one_pos hα₁ hα₂ hhold
      (complexLoopToCircle_circleMk one_pos hFper) (by fun_prop) hFd]
    dsimp only [F, F']; simp_rw [fun t => p2_eim A ε n t]
    set ω := (n : ℝ) - 1
    have hω : 0 < ω := by dsimp [ω]; linarith [hn.1]
    have hic : IntervalIntegrable (fun t => cos (ω * t)) volume 0 (2 * π) := p2_ii (by fun_prop)
    have hci : (∫ t in 0..2 * π, cos (ω * t)) = 0 := by
      have hprim : ∀ t ∈ uIcc (0 : ℝ) (2 * π),
          HasDerivAt (fun s : ℝ => sin (ω * s) / ω) (cos (ω * t)) t := fun t _ =>
        ((((hasDerivAt_id' t).const_mul ω).sin).div_const ω).congr_deriv
          (by rw [mul_one, mul_div_cancel_right₀ _ hω.ne'])
      rw [integral_eq_sub_of_hasDerivAt hprim hic,
        show ω * (2 * π) = ((n - 1 : ℕ) : ℝ) * (2 * π) by
          dsimp [ω]; rw [Nat.cast_sub hn1, Nat.cast_one],
        (Nat.rec (by simp) (fun j ih => by push_cast; rw [add_one_mul, sin_add_two_pi, ih])
          (n - 1) : sin (((n - 1 : ℕ) : ℝ) * (2 * π)) = 0), mul_zero, sin_zero, zero_div,
        sub_self]
    rw [integral_add p2_ci (hic.const_mul ((n + 1 : ℝ) * A * ε)),
      integral_const, sub_zero, smul_eq_mul, integral_const_mul, hci, mul_zero, add_zero]; ring
  have hn1mα : M < (n : ℝ) ^ (1 - α) := by
    have hrp := rpow_lt_rpow (by positivity) hn.2.2 h1mα
    rwa [← rpow_mul (by positivity), one_div_mul_cancel h1mα.ne', rpow_one] at hrp
  have hmul := mul_lt_mul_of_pos_left
    (show R₀ ^ 2 / h₀ ^ α < (1 / 16) * (n : ℝ) ^ (1 - α) by dsimp [M] at hn1mα; linarith)
    (rpow_pos_of_pos hnp (-α))
  have hnε : (n : ℝ) * ε ^ 2 = (n : ℝ) ^ (-α) * ((1 / 16) * (n : ℝ) ^ (1 - α)) := by
    dsimp [ε]
    rw [mul_pow, p2_rp2 hnp.le]
    have hp1 : (n : ℝ) * (n : ℝ) ^ (2 * -α) = (n : ℝ) ^ (1 - 2 * α) := by
      rw [show 1 - 2 * α = (1 : ℝ) + 2 * -α by ring, rpow_add hnp, rpow_one]
    have hp2 : (n : ℝ) ^ (-α) * (n : ℝ) ^ (1 - α) = (n : ℝ) ^ (1 - 2 * α) := by
      rw [← rpow_add hnp, show -α + (1 - α) = 1 - 2 * α by ring]
    linear_combination (1 / 16) * hp1 - (1 / 16) * hp2
  have hgain : R₀ ^ 2 < A ^ 2 + (n : ℝ) * ε ^ 2 := by
    have h2δ : 2 * δ * R₀ ^ 2 = (n : ℝ) ^ (-α) * (R₀ ^ 2 / h₀ ^ α) := by dsimp [δ, ε]; ring
    have hAsq : A ^ 2 = R₀ ^ 2 - 2 * δ * R₀ ^ 2 + δ ^ 2 * R₀ ^ 2 := by dsimp [A]; ring
    linarith [show 0 ≤ δ ^ 2 * R₀ ^ 2 by positivity]
  exact ⟨g₁, hhold, harea.symm ▸ mul_lt_mul_of_pos_left hgain pi_pos⟩

/-- For every `r > 0` and `α ∈ (1 / 2, 1)`, some admissible `α`-Hölder loop encloses strictly more
area than both the signed and unsigned areas of every admissible curve mapping into a circle. -/
theorem holder_circle_never_optimal {r α : ℝ} (hr : 0 < r) (hα : α ∈ Set.Ioo (1 / 2) 1) :
    ∃ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2), IsHolderCurve r α g ∧
        Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) < enclosedArea r g ∧
        ∀ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
          IsHolderCurve r α f → MapsIntoCircle r f → enclosedArea r f < enclosedArea r g ∧
              unsignedEnclosedArea r f < enclosedArea r g := by
  obtain ⟨g₁, hg₁, hlt₁⟩ := p2_epu hα.1 hα.2
  have hlt : π * p2_R α ^ 2 * r ^ (2 * α) < enclosedArea r (rescaleHolderCurve hr α g₁) := by
    rw [enclosedArea_rescale_eq hr (by linarith [hα.1]) g₁, mul_comm (π * p2_R α ^ 2)]
    exact mul_lt_mul_of_pos_left hlt₁ (rpow_pos_of_pos hr _)
  exact ⟨_, (enclosedArea_rescale_domain hr (by linarith [hα.1]) g₁).mp hg₁, hlt,
    fun _ hf hc => ⟨(p2_cle hr hα.1 hα.2 hf hc).1.trans_lt hlt,
      (p2_cle hr hα.1 hα.2 hf hc).2.trans_lt hlt⟩⟩

/-- Disproof of the planar Hölder circle isoperimetric claim: circles do not maximize enclosed
area among admissible `α`-Hölder curves for `r > 0` and `α ∈ (1 / 2, 1)`. -/
theorem holder_isoperimetric_circle_disproof : ¬ (∀ (r α : ℝ), 0 < r → 1 / 2 < α → α < 1 →
      ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
        IsHolderCurve r α f ∧ MapsOntoCircle r f ∧
          ∀ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
            IsHolderCurve r α g → enclosedArea r g ≤ enclosedArea r f) := by
  intro hall
  obtain ⟨f, hf, ⟨c, R, hR, hrange⟩, hmax⟩ := hall 1 (3 / 4) one_pos (by norm_num) (by norm_num)
  obtain ⟨g, hg, _, hst⟩ :=
    holder_circle_never_optimal (r := 1) (α := 3 / 4) one_pos ⟨by norm_num, by norm_num⟩
  exact not_le_of_gt (hst f hf ⟨c, R, hR.le, hrange.subset⟩).1 (hmax g hg)

private lemma p2_psq (ρ₁ ρ₂ a b : ℝ) :
    ‖ρ₁ • planeVec (cos a) (sin a) - ρ₂ • planeVec (cos b) (sin b)‖ ^ 2 =
      (1 - cos (a - b)) * (ρ₁ ^ 2 + ρ₂ ^ 2) + cos (a - b) * (ρ₁ - ρ₂) ^ 2 := by
  rw [planeVec_smul, planeVec_smul, planeVec_sub, planeVec_norm_sq]
  linear_combination ρ₁ ^ 2 * cos_sq_add_sin_sq a + ρ₂ ^ 2 * cos_sq_add_sin_sq b +
    2 * ρ₁ * ρ₂ * cos_sub a b

private lemma p2_star_shaped_rigidity {r α : ℝ} (hr : 0 < r) (hα : α ∈ Set.Ico (Real.pi / 4) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)}
    (hf : IsHolderCurve r α f) (hstar : IsPolarStarShaped r f) :
    enclosedArea r f ≤ Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ∧ (Real.pi / 4 < α →
        (enclosedArea r f = Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ↔
          ∃ c : EuclideanSpace ℝ (Fin 2),
            IsUniformCircleParam r c (optimalCircleRadius α * r ^ α) f)) := by
  have hα₁ : 1 / 2 < α := by linarith [hα.1, p2_π3]
  have hα₀ : 0 < α := by linarith
  obtain ⟨c, φ₀, ρ, hρc, hρp, hρn, hfp⟩ := hstar
  have hfmk : ∀ t, f (circleMk hr.le t) = c + ρ t • planeVec (cos (t + φ₀)) (sin (t + φ₀)) :=
    fun t => hfp t (circleMk hr.le t) rfl
  have harea := polar_starShaped_enclosedArea hr hα₁ hα.2 hf hρc hρp hρn hfmk
  obtain ⟨hθ, hrt⟩ := p2_θs hα₀ hα.2
  set h := p2_θ α
  set R₀ := p2_R α
  obtain ⟨hRp, hReq, _⟩ := p2_rsp hθ hrt
  have hkh : p2_κ (h / 2) = α := p2_θk hα₀ hα.2
  have hkpi4 : p2_κ (π / 4) = π / 4 := by
    rw [p2_κ, cos_pi_div_four, sin_pi_div_four, mul_div_cancel_right₀ _ (by positivity)]
  have hh_le : h ≤ π / 2 := le_of_not_gt (fun hgt => not_lt_of_ge hα.1 (by
    rw [← hkpi4, ← hkh]
    exact p2_κa ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨half_pos hθ.1, by linarith [hθ.2]⟩ (by linarith)))
  have hcnn : 0 ≤ cos h := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hh_le⟩
  have hsh := p2_shp ⟨hθ.1, hθ.2.le⟩
  have h1c : 0 < 1 - cos h := by rw [← p2_sh2]; positivity
  have hpw : ∀ t, (1 - cos h) * (ρ (t + h) ^ 2 + ρ t ^ 2) + cos h * (ρ (t + h) - ρ t) ^ 2 ≤
        2 * (1 - cos h) * (R₀ ^ 2 * r ^ (2 * α)) := fun t => by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((isHolderCurve_iff_shift hr hα₀ f).mp hf t h ⟨hθ.1, hθ.2.le⟩) 2
    rw [hfmk (t + h), hfmk t, add_sub_add_left_eq_sub, p2_psq,
      show t + h + φ₀ - (t + φ₀) = h by ring, mul_rpow hr.le hθ.1.le, mul_pow,
      p2_rp2 hr.le, show h ^ α = R₀ * (2 * sin (h / 2)) from
        ((eq_div_iff (mul_ne_zero two_ne_zero hsh.ne')).mp hReq).symm] at hsq
    exact hsq.trans_eq (by rw [← p2_sh2]; ring)
  have hi_sq : IntervalIntegrable (fun t => ρ t ^ 2) volume 0 (2 * π) := p2_ii (hρc.pow 2)
  have hi_sh : IntervalIntegrable (fun t => ρ (t + h) ^ 2) volume 0 (2 * π) :=
    p2_ii ((hρc.comp (continuous_id.add continuous_const)).pow 2)
  have hdfc : Continuous fun t => (ρ (t + h) - ρ t) ^ 2 :=
    ((hρc.comp (continuous_id.add continuous_const)).sub hρc).pow 2
  have hi_df := p2_ii (a := 0) (b := 2 * π) hdfc
  have hshe : (∫ t in 0..2 * π, ρ (t + h) ^ 2) = ∫ t in 0..2 * π, ρ t ^ 2 := by
    have h0 := p2_shi (φ := fun t => ρ t ^ 2) (hρc.pow 2)
      (fun t => by rw [hρp t, add_zero]) h
    rw [mul_zero, integral_sub hi_sh hi_sq] at h0; exact sub_eq_zero.mp h0
  have hii : cos h * (∫ t in 0..2 * π, (ρ (t + h) - ρ t) ^ 2) ≤
      4 * (1 - cos h) * (π * R₀ ^ 2 * r ^ (2 * α) - enclosedArea r f) := by
    have hi1 := (hi_sh.add hi_sq).const_mul (1 - cos h)
    have hi2 := hi_df.const_mul (cos h)
    have hle := integral_mono_on two_pi_pos.le (hi1.add hi2) p2_ci (fun t _ => hpw t)
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_add hi_sh hi_sq,
      hshe, integral_const, sub_zero, smul_eq_mul] at hle
    have ha : (1 - cos h) * ∫ t in 0..2 * π, ρ t ^ 2 = 2 * (1 - cos h) * enclosedArea r f := by
      rw [harea]; ring
    linarith
  have hdn : 0 ≤ ∫ t in 0..2 * π, (ρ (t + h) - ρ t) ^ 2 :=
    integral_nonneg (μ := volume) two_pi_pos.le (fun _ _ => sq_nonneg _)
  have hsub_nn := nonneg_of_mul_nonneg_right (le_trans (mul_nonneg hcnn hdn) hii) (by positivity)
  refine ⟨by linarith, fun hα_gt => ⟨fun heq => ?_, fun ⟨_, hu⟩ => (p2_upr hr hα₀ hα.2 hu).2.2.1⟩⟩
  have hh_lt : h < π / 2 := lt_of_le_of_ne hh_le (fun he => hα_gt.ne (by
      rw [show h / 2 = π / 4 by linarith, hkpi4] at hkh; exact hkh))
  have hcp : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hh_lt⟩
  rw [heq, sub_self, mul_zero] at hii
  have hρh : ∀ t, ρ (t + h) = ρ t := fun t => sub_eq_zero.mp (sq_eq_zero_iff.mp
    (p2_zoi hdfc (fun s => by
        dsimp; rw [show s + 2 * π + h = s + h + 2 * π by ring, hρp, hρp])
      (fun _ => sq_nonneg _)
      (le_antisymm (nonpos_of_mul_nonpos_right hii hcp) hdn) t))
  have hρl : ∀ t, ρ t ^ 2 ≤ R₀ ^ 2 * r ^ (2 * α) := fun t => by
    have hp := hpw t
    rw [hρh t, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hp
    exact le_of_mul_le_mul_left (a := 2 * (1 - cos h)) (by linarith) (by positivity)
  have hgi : (∫ t in 0..2 * π, (R₀ ^ 2 * r ^ (2 * α) - ρ t ^ 2)) = 0 := by
    rw [integral_sub p2_ci hi_sq, integral_const, sub_zero, smul_eq_mul]; linarith [harea, heq]
  have hgz := p2_zoi (continuous_const.sub (hρc.pow 2))
    (fun s => by dsimp; rw [hρp s]) (fun s => sub_nonneg.mpr (hρl s)) hgi
  refine ⟨c, φ₀, fun t x hx => ?_⟩
  have hgt : R₀ ^ 2 * r ^ (2 * α) - ρ t ^ 2 = 0 := hgz t
  have hρe : ρ t = R₀ * r ^ α := (sq_eq_sq₀ (hρn t) (by positivity)).mp
    (by rw [mul_pow, p2_rp2 hr.le]; linarith)
  rw [hfp t x hx, hρe]

end

/-! ### Pillar 3: Quantitative bounds, attainment, fractal roughness, and self-overlap -/

section

open MeasureTheory Filter Set

private noncomputable def p3_sincSq (u : ℝ) : ℝ :=
  (Real.sin u / u) ^ 2

private noncomputable def p3_sincSqInt (R : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..R, p3_sincSq u

private lemma p3_sincSq_nonneg (u : ℝ) : 0 ≤ p3_sincSq u := sq_nonneg _

private lemma p3_sincSq_le_one (u : ℝ) : p3_sincSq u ≤ 1 := by
  by_cases hu : u = 0
  · simp [p3_sincSq, hu]
  · rw [p3_sincSq, sq_le_one_iff_abs_le_one, abs_div]
    exact (div_le_one (abs_pos.mpr hu)).mpr Real.abs_sin_le_abs

private lemma p3_sincSq_int (a b : ℝ) : IntervalIntegrable p3_sincSq volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    ((Real.continuous_sin.measurable.div measurable_id).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun u =>
      (Real.norm_of_nonneg (p3_sincSq_nonneg u)).trans_le (p3_sincSq_le_one u))

private lemma p3_sincSqInt_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ p3_sincSqInt R :=
  intervalIntegral.integral_nonneg hR fun u _ => p3_sincSq_nonneg u

private lemma p3_sincSqInt_mono {R₁ R₂ : ℝ} (h₁₂ : R₁ ≤ R₂) :
    p3_sincSqInt R₁ ≤ p3_sincSqInt R₂ := by
  have h0 : 0 ≤ ∫ u in R₁..R₂, p3_sincSq u :=
    intervalIntegral.integral_nonneg h₁₂ fun u _ => p3_sincSq_nonneg u
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (p3_sincSq_int 0 R₁) (p3_sincSq_int R₁ R₂)
  change p3_sincSqInt R₁ + _ = p3_sincSqInt R₂ at hadd
  linarith

private lemma p3_sincSqConst_pos : 0 < sincSqConst := by
  have hpi : 0 < Real.pi := Real.pi_pos
  change 0 < p3_sincSqInt (Real.pi / 2)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (p3_sincSq_int 0 (Real.pi / 6)) (p3_sincSq_int (Real.pi / 6) (Real.pi / 2))
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..(Real.pi / 6), p3_sincSq u :=
    intervalIntegral.integral_nonneg (by positivity) fun u _ => p3_sincSq_nonneg u
  have h2 : ∫ _ in (Real.pi / 6)..(Real.pi / 2), (1 / Real.pi ^ 2 : ℝ) ≤
      ∫ u in (Real.pi / 6)..(Real.pi / 2), p3_sincSq u := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (p3_sincSq_int _ _) fun u hu => ?_
    have hsin : (1 / 2 : ℝ) ≤ Real.sin u := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hu.1]) hu.2 hu.1
    have hdiv : 1 / Real.pi ≤ Real.sin u / u :=
      (div_le_div_iff₀ hpi (by linarith [hu.1])).mpr (by nlinarith [hu.2])
    calc 1 / Real.pi ^ 2 = (1 / Real.pi) ^ 2 := by ring
      _ ≤ p3_sincSq u := sq_le_sq' (by linarith [show 0 < 1 / Real.pi by positivity]) hdiv
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : 0 < (Real.pi / 2 - Real.pi / 6) * (1 / Real.pi ^ 2) :=
    mul_pos (by linarith) (by positivity)
  change _ + _ = p3_sincSqInt (Real.pi / 2) at hadd
  linarith

private lemma p3_sincSq_block {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    (b - a) * p3_sincSq b - 2 * (b - a) ^ 2 ≤ ∫ u in a..b, p3_sincSq u ∧
      ∫ u in a..b, p3_sincSq u ≤ (b - a) * p3_sincSq b + 2 * (b - a) ^ 2 := by
  let sc : ℝ → ℝ := fun w => ∫ t in (0 : ℝ)..1, Real.cos (w * t)
  have hsci : ∀ w : ℝ, IntervalIntegrable (fun t : ℝ => Real.cos (w * t)) volume 0 1 :=
    fun _ => (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hsce : ∀ w : ℝ, w ≠ 0 → sc w = Real.sin w / w := fun w hw => by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.sin (w * s) / w) (Real.cos (w * t)) t := fun t _ => by
      simpa [mul_div_cancel_right₀ _ hw] using ((hasDerivAt_id t).const_mul w).sin.div_const w
    dsimp only [sc]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hsci w)]; simp
  have hscb : ∀ w : ℝ, |sc w| ≤ 1 := fun w => by
    by_cases hw : w = 0
    · simp [sc, hw]
    · rw [hsce w hw, abs_div]; exact (div_le_one (abs_pos.mpr hw)).mpr Real.abs_sin_le_abs
  have hscl : ∀ u : ℝ, |sc u ^ 2 - sc b ^ 2| ≤ 2 * |u - b| := fun u => by
    have hd : |sc u - sc b| ≤ |u - b| := by
      calc |sc u - sc b| = |∫ t in (0 : ℝ)..1, (Real.cos (u * t) - Real.cos (b * t))| := by
            rw [intervalIntegral.integral_sub (hsci u) (hsci b)]
        _ ≤ ∫ t in (0 : ℝ)..1, |Real.cos (u * t) - Real.cos (b * t)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, |u - b| := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((hsci u).sub (hsci b)).norm intervalIntegrable_const fun t ht => ?_
            calc |Real.cos (u * t) - Real.cos (b * t)|
                ≤ |(u - b) * t| := by simpa [sub_mul] using Real.abs_cos_sub_cos_le (u * t) (b * t)
              _ = |u - b| * t := by rw [abs_mul, abs_of_nonneg ht.1]
              _ ≤ |u - b| := mul_le_of_le_one_right (abs_nonneg _) ht.2
        _ = |u - b| := by simp
    rw [show sc u ^ 2 - sc b ^ 2 = (sc u - sc b) * (sc u + sc b) by ring, abs_mul]
    linarith [mul_le_mul hd (show |sc u + sc b| ≤ 2 by
      linarith [abs_add_le (sc u) (sc b), hscb u, hscb b]) (abs_nonneg _) (abs_nonneg _)]
  have hae : EqOn p3_sincSq (fun u => sc u ^ 2) (uIoc a b) := fun u hu => by
    rw [uIoc_of_le hab] at hu; dsimp only; rw [hsce u (lt_of_le_of_lt ha hu.1).ne']; rfl
  have hsc2i : IntervalIntegrable (fun u => sc u ^ 2) volume a b := (p3_sincSq_int a b).congr hae
  have hpt : ∀ u ∈ Icc a b,
      p3_sincSq b - 2 * (b - a) ≤ sc u ^ 2 ∧ sc u ^ 2 ≤ p3_sincSq b + 2 * (b - a) := fun u hu => by
    have h1 : |sc u ^ 2 - p3_sincSq b| ≤ 2 * (b - a) := by
      rw [show p3_sincSq b = sc b ^ 2 by rw [hsce b hb.ne']; rfl]
      exact (hscl u).trans (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1])
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hae)]
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hsc2i
    fun u hu => (hpt u hu).1
  have hhi := intervalIntegral.integral_mono_on hab hsc2i intervalIntegrable_const
    fun u hu => (hpt u hu).2
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨by nlinarith, by nlinarith⟩

private lemma p3_norm_exp_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  set u : ℂ := ((θ / 2 : ℝ) : ℂ)
  have hfac : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (u * Complex.I) * ((2 : ℂ) * (Real.sin (θ / 2) : ℂ) * Complex.I) := by
    have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (u * Complex.I) * Complex.exp (u * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; simp only [u]; push_cast; ring
    have h2 : (1 : ℂ) = Complex.exp (u * Complex.I) * Complex.exp ((-u) * Complex.I) := by
      rw [← Complex.exp_add]; simp
    have h3 : Complex.exp (u * Complex.I) - Complex.exp ((-u) * Complex.I) =
        (2 : ℂ) * (Real.sin (θ / 2) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [u, Complex.ofReal_sin]; ring
    rw [h1, h2, ← mul_sub, h3]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]

private lemma p3_sincSq_parseval {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasSum (fun n : ℕ => p3_sincSq (((n : ℝ) + 1) * δ)) ((Real.pi - δ) / (2 * δ)) := by
  have hδ0 : 0 < δ := hδ.1
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  let h : ℝ := 2 * δ
  have hh0 : 0 < h := by positivity
  have hhT : h < 2 * Real.pi := by linarith [hδ.2]
  let g : ℝ → ℂ := (Ioc 0 h).indicator fun _ => 1
  have hL2 : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    MemLp.of_bound (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by by_cases hx : x ∈ Ioc 0 h <;> simp [g, hx])
  have hpars := hasSum_sq_fourierCoeffOn hT hL2
  have hval : ∀ k : ℤ, ‖fourierCoeffOn hT g k‖ ^ 2 =
      if k = 0 then (δ / Real.pi) ^ 2 else (δ / Real.pi) ^ 2 * p3_sincSq ((k : ℝ) * δ) := by
    intro k
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul]
    have hsp : (∫ x in (0 : ℝ)..(2 * Real.pi),
          fourier (-k) (x : AddCircle (2 * Real.pi)) • g x) =
        ∫ x in (0 : ℝ)..h, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
      have hec : Continuous fun x : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      let fn : ℝ → ℂ := (Ioc 0 h).indicator fun x => Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
      have heq : EqOn (fun x : ℝ => fourier (-k) (x : AddCircle (2 * Real.pi)) • g x)
          fn (uIoc 0 (2 * Real.pi)) := fun x _ => by
        by_cases hx : x ∈ Ioc 0 h
        · simp only [g, fn, indicator_of_mem hx, smul_eq_mul, mul_one, fourier_coe_apply]
          congr 1; push_cast; field_simp [Real.pi_ne_zero]
        · simp [g, fn, indicator_of_notMem hx]
      have h1 : EqOn (fun x : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) fn (uIoc 0 h) :=
        fun x hx => (indicator_of_mem (by rwa [uIoc_of_le hh0.le] at hx)
          (fun x : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))).symm
      have h2 : EqOn (fun _ : ℝ => (0 : ℂ)) fn (uIoc h (2 * Real.pi)) := fun x hx => by
        rw [uIoc_of_le hhT.le] at hx
        exact (indicator_of_notMem (fun hm => not_lt.mpr hm.2 hx.1) _).symm
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall heq),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((hec.intervalIntegrable 0 h).congr h1) (intervalIntegrable_const.congr h2),
        ← intervalIntegral.integral_congr_ae (Eventually.of_forall h1),
        ← intervalIntegral.integral_congr_ae (Eventually.of_forall h2),
        intervalIntegral.integral_zero, add_zero]
    rw [hsp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hT.le), mul_pow]
    by_cases hk : k = 0
    · simp only [hk, if_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hh0.le, h]
      field_simp [Real.pi_ne_zero]
    · rw [if_neg hk]
      set c : ℂ := -Complex.I * (k : ℂ)
      have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hd : ∀ t ∈ uIcc (0 : ℝ) h,
          HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
            (Complex.exp (c * (t : ℂ))) t := fun t _ => by
        simpa [mul_div_cancel_right₀ _ hc] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp.div_const c
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 h)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← sub_div, norm_div]
      have hce : c * (h : ℂ) = Complex.I * ((-(k : ℝ) * h : ℝ) : ℂ) := by
        simp only [c]; push_cast; ring
      have hcn : ‖c‖ = |(k : ℝ)| := by simp [c, ← Complex.ofReal_intCast, Real.norm_eq_abs]
      have hsn : |Real.sin (-(k : ℝ) * h / 2)| = |Real.sin ((k : ℝ) * δ)| := by
        rw [show -(k : ℝ) * h / 2 = -((k : ℝ) * δ) by simp only [h]; ring, Real.sin_neg, abs_neg]
      have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      rw [hce, p3_norm_exp_sub_one, hcn, hsn, div_pow, mul_pow, sq_abs, sq_abs, p3_sincSq]
      field_simp [Real.pi_ne_zero, hkr, hδ0.ne']
  have hrhs : (2 * Real.pi - 0)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), ‖g x‖ ^ 2 = δ / Real.pi := by
    have hgn : (fun x : ℝ => ‖g x‖ ^ 2) = (Ioc 0 h).indicator fun _ => (1 : ℝ) := by
      ext x; by_cases hx : x ∈ Ioc 0 h <;> simp [g, hx]
    rw [sub_zero, smul_eq_mul, hgn, intervalIntegral.integral_of_le hT.le,
      integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left hhT.le,
      Real.volume_real_Ioc_of_le hh0.le, sub_zero]
    simp only [h]; field_simp [Real.pi_ne_zero]
  rw [hrhs] at hpars
  let a : ℕ → ℝ := fun n =>
    if n = 0 then (δ / Real.pi) ^ 2 else (δ / Real.pi) ^ 2 * p3_sincSq ((n : ℝ) * δ)
  have hpair : HasSum (fun n : ℕ => a n + a (n + 1)) (δ / Real.pi) :=
    hpars.nat_add_neg_add_one.congr_fun fun n => by
      rw [hval (n : ℤ), hval (-((n : ℤ) + 1))]
      have hneg : -((n : ℤ) + 1) ≠ 0 := by omega
      have hev : p3_sincSq ((-((n : ℤ) + 1) : ℤ) * δ) = p3_sincSq (((n + 1 : ℕ) : ℝ) * δ) := by
        simp only [p3_sincSq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
          Nat.cast_add, Nat.cast_one, neg_mul, Real.sin_neg, neg_div_neg_eq]
      simp only [a, Int.natCast_eq_zero, Int.cast_natCast, if_neg hneg, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, if_false, hev]
  have hann : ∀ n : ℕ, 0 ≤ a n := fun n => by
    dsimp only [a]; split_ifs
    · exact sq_nonneg _
    · exact mul_nonneg (sq_nonneg _) (p3_sincSq_nonneg _)
  have has : Summable a :=
    Summable.of_nonneg_of_le hann (fun n => by linarith [hann (n + 1)]) hpair.summable
  have ha1 : HasSum (fun n : ℕ => a (n + 1)) (∑' n : ℕ, a n - a 0) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr has.hasSum
  have h2s : ∑' n : ℕ, a (n + 1) = (δ / Real.pi - (δ / Real.pi) ^ 2) / 2 := by
    have ha0 : a 0 = (δ / Real.pi) ^ 2 := if_pos rfl
    linarith [(has.hasSum.add ha1).unique hpair, ha1.tsum_eq]
  have hpos : HasSum (fun n : ℕ => (δ / Real.pi) ^ 2 * p3_sincSq (((n : ℝ) + 1) * δ))
      ((δ / Real.pi - (δ / Real.pi) ^ 2) / 2) :=
    (h2s ▸ ha1.summable.hasSum).congr_fun fun n => by simp [a, Nat.cast_add]
  have hmul : HasSum (fun n : ℕ => p3_sincSq (((n : ℝ) + 1) * δ))
      (((δ / Real.pi) ^ 2)⁻¹ * ((δ / Real.pi - (δ / Real.pi) ^ 2) / 2)) :=
    (hpos.mul_left ((δ / Real.pi) ^ 2)⁻¹).congr_fun fun n =>
      (inv_mul_cancel_left₀ (pow_ne_zero 2 (div_pos hδ0 Real.pi_pos).ne') _).symm
  rwa [show ((δ / Real.pi) ^ 2)⁻¹ * ((δ / Real.pi - (δ / Real.pi) ^ 2) / 2) =
    (Real.pi - δ) / (2 * δ) by field_simp [hδ0.ne', Real.pi_ne_zero]] at hmul

private lemma p3_sincSqInt_tendsto : Tendsto p3_sincSqInt atTop (nhds (Real.pi / 2)) := by
  have hbds : ∀ R : ℝ, 0 < R →
      Real.pi / 2 - 1 / R ≤ p3_sincSqInt R ∧ p3_sincSqInt R ≤ Real.pi / 2 := fun R hR => by
    have hstep : ∀ N : ℕ, 1 ≤ N → R / (N : ℝ) < Real.pi →
        Real.pi / 2 - 1 / R - (R / 2 + 2 * R ^ 2) * (N : ℝ)⁻¹ ≤ p3_sincSqInt R ∧
          p3_sincSqInt R ≤ Real.pi / 2 + 2 * R ^ 2 * (N : ℝ)⁻¹ := fun N hN hRN => by
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      set δ : ℝ := R / (N : ℝ)
      have hδ0 : 0 < δ := div_pos hR hNp
      have hRδ : (N : ℝ) * δ = R := mul_div_cancel₀ R hNp.ne'
      have hdec : p3_sincSqInt R =
          ∑ n ∈ Finset.range N, ∫ u in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), p3_sincSq u := by
        have hg : ∀ m : ℕ, p3_sincSqInt ((m : ℝ) * δ) =
            ∑ n ∈ Finset.range m, ∫ u in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), p3_sincSq u := by
          intro m; induction m with
          | zero => simp [p3_sincSqInt]
          | succ k ih =>
            rw [Finset.sum_range_succ, ← ih, Nat.cast_succ]
            exact (intervalIntegral.integral_add_adjacent_intervals
              (p3_sincSq_int _ _) (p3_sincSq_int _ _)).symm
        rw [← hRδ, hg N]
      have hblk : ∀ n : ℕ,
          δ * p3_sincSq (((n : ℝ) + 1) * δ) - 2 * δ ^ 2 ≤
            ∫ u in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), p3_sincSq u ∧
          ∫ u in ((n : ℝ) * δ)..(((n : ℝ) + 1) * δ), p3_sincSq u ≤
            δ * p3_sincSq (((n : ℝ) + 1) * δ) + 2 * δ ^ 2 := fun n => by
        simpa [show ((n : ℝ) + 1) * δ - (n : ℝ) * δ = δ by ring] using
          p3_sincSq_block (a := (n : ℝ) * δ) (b := ((n : ℝ) + 1) * δ)
            (by positivity) (by linarith) (mul_pos (by positivity) hδ0)
      have hpars := p3_sincSq_parseval ⟨hδ0, hRN⟩
      have hts : Summable fun k : ℕ => p3_sincSq ((((k + N : ℕ) : ℝ) + 1) * δ) :=
        hpars.summable.comp_injective (add_left_injective N)
      have hfin : ∀ M : ℕ, ∑ k ∈ Finset.range M, p3_sincSq ((((k + N : ℕ) : ℝ) + 1) * δ) ≤
          1 / ((N : ℝ) * δ ^ 2) := fun M => by
        have htel : ∑ k ∈ Finset.range M,
            (1 / ((N : ℝ) + (k : ℝ)) - 1 / ((N : ℝ) + (k : ℝ) + 1)) =
            1 / (N : ℝ) - 1 / ((N : ℝ) + (M : ℝ)) := by
          induction M with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc]; ring
        refine (Finset.sum_le_sum (g := fun k : ℕ =>
          (1 / δ ^ 2) * (1 / ((N : ℝ) + (k : ℝ)) - 1 / ((N : ℝ) + (k : ℝ) + 1))) fun k _ =>
          ?_).trans ?_
        · set m : ℝ := (N : ℝ) + (k : ℝ)
          have hm1 : 0 < m := by positivity
          have hm2 : 0 < m + 1 := by positivity
          rw [p3_sincSq, div_pow, Nat.cast_add, add_comm (k : ℝ)]
          refine (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)).trans ?_
          rw [mul_pow, show 1 / ((m + 1) ^ 2 * δ ^ 2) = (1 / δ ^ 2) * (1 / (m + 1) ^ 2) by
            field_simp [hδ0.ne', hm2.ne']]
          refine mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (mul_pos hm1 hm2)
            (by nlinarith)).trans_eq ?_) (by positivity)
          field_simp [hm1.ne', hm2.ne']; ring
        · rw [← Finset.mul_sum, htel,
            show 1 / ((N : ℝ) * δ ^ 2) = (1 / δ ^ 2) * (1 / (N : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      have htail : δ * ∑' k : ℕ, p3_sincSq ((((k + N : ℕ) : ℝ) + 1) * δ) ≤ 1 / R :=
        (mul_le_mul_of_nonneg_left (hts.tsum_le_of_sum_range_le hfin) hδ0.le).trans_eq
          (by rw [← hRδ]; field_simp [hδ0.ne', hNp.ne'])
      have htail_nn : 0 ≤ δ * ∑' k : ℕ, p3_sincSq ((((k + N : ℕ) : ℝ) + 1) * δ) :=
        mul_nonneg hδ0.le (tsum_nonneg fun _ => p3_sincSq_nonneg _)
      have htot : δ * (∑ n ∈ Finset.range N, p3_sincSq (((n : ℝ) + 1) * δ)) +
          δ * ∑' k : ℕ, p3_sincSq ((((k + N : ℕ) : ℝ) + 1) * δ) = Real.pi / 2 - δ / 2 := by
        rw [← mul_add, hpars.summable.sum_add_tsum_nat_add N, hpars.tsum_eq]
        field_simp [hδ0.ne']
      have herr : (N : ℝ) * (2 * δ ^ 2) = 2 * R ^ 2 * (N : ℝ)⁻¹ := by
        simp only [δ]; field_simp [hNp.ne']
      have hlo := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => (hblk n).1
      have hhi := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => (hblk n).2
      simp only [← hdec, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlo hhi
      have hδ2 : δ / 2 = (R / 2) * (N : ℝ)⁻¹ := by simp only [δ]; ring
      exact ⟨by linarith, by linarith⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R / Real.pi)
    have hinv : Tendsto (fun k : ℕ => ((k + N₀ + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1)))
    have hok : ∀ k : ℕ, 1 ≤ k + N₀ + 1 ∧ R / ((k + N₀ + 1 : ℕ) : ℝ) < Real.pi := fun k => by
      refine ⟨by omega, (div_lt_iff₀ (by positivity)).mpr ?_⟩
      have h1 : (N₀ : ℝ) ≤ ((k + N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ k + N₀ + 1)
      exact ((div_lt_iff₀ Real.pi_pos).mp hN₀).trans_le (by nlinarith [Real.pi_pos])
    have ht1 : Tendsto (fun k : ℕ =>
        Real.pi / 2 - 1 / R - (R / 2 + 2 * R ^ 2) * ((k + N₀ + 1 : ℕ) : ℝ)⁻¹)
        atTop (nhds (Real.pi / 2 - 1 / R)) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (R / 2 + 2 * R ^ 2))
    have ht2 : Tendsto (fun k : ℕ =>
        Real.pi / 2 + 2 * R ^ 2 * ((k + N₀ + 1 : ℕ) : ℝ)⁻¹) atTop (nhds (Real.pi / 2)) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul (2 * R ^ 2))
    exact ⟨le_of_tendsto' ht1 fun k => (hstep _ (hok k).1 (hok k).2).1,
      ge_of_tendsto' ht2 fun k => (hstep _ (hok k).1 (hok k).2).2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; simpa [one_div] using (hbds R hR).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hbds R hR).2

private lemma p3_fourier_shift_finset_le {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {h : ℝ} (hh : h ∈ Ioc 0 Real.pi) (S : Finset ℤ) :
    ∑ k ∈ S, 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 ≤
      (r * h) ^ (2 * α) := by
  have hle1 := sum_le_hasSum S (fun _ _ => by positivity) (holder_fourier_shift_hasSum hr hα hf h)
  have hsh := (isHolderCurve_iff_shift hr hα f).mp hf
  have hfc := holder_continuous hr hα hf
  have hct : Continuous fun t : ℝ => ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2 :=
    (((hfc.comp ((circleMk_continuous hr.le).comp (continuous_id.add continuous_const))).sub
      (hfc.comp (circleMk_continuous hr.le))).norm).pow 2
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ ^ 2 ≤
      2 * Real.pi * (r * h) ^ (2 * α) := by
    have hle := intervalIntegral.integral_mono_on (μ := volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (hct.intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (c := (r * h) ^ (2 * α))) fun t _ => by
        have hnn : 0 ≤ (r * h) ^ α := Real.rpow_nonneg (mul_nonneg hr.le hh.1.le) α
        have hnm : 0 ≤ ‖f (circleMk hr.le (t + h)) - f (circleMk hr.le t)‖ := norm_nonneg _
        refine (sq_le_sq' (by linarith) (hsh t h hh)).trans_eq ?_
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg hr.le hh.1.le), Nat.cast_ofNat,
          mul_comm α 2]
    simpa using hle
  exact hle1.trans ((mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _))

private lemma p3_fourier_weighted_sinc_le {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {B : ℝ} (hB : B ∈ Ioc 0 Real.pi) (S : Finset ℤ) :
    ∑ k ∈ S, 2 * |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 * p3_sincSqInt (|(k : ℝ)| * B / 2) ≤
      r ^ (2 * α) * B ^ (2 * α - 1) / (2 * α - 1) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have h2α1 : 0 < 2 * α - 1 := by linarith [hα.1]
  have hB0 : 0 < B := hB.1
  have hstep : ∀ δ : ℝ, 0 < δ → δ < B →
      ∑ k ∈ S, 2 * |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 *
          (p3_sincSqInt (|(k : ℝ)| * B / 2) - p3_sincSqInt (|(k : ℝ)| * δ / 2)) ≤
        r ^ (2 * α) * B ^ (2 * α - 1) / (2 * α - 1) := fun δ hδ hδB => by
    have hfi : ∀ k : ℤ, IntervalIntegrable
        (fun h : ℝ => 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 / h ^ 2)
        volume δ B := fun k => ContinuousOn.intervalIntegrable fun h hh => by
      rw [uIcc_of_le hδB.le] at hh
      exact ((((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const 2)).pow 2).const_mul 4).mul
        continuous_const).continuousAt.continuousWithinAt.div
        (continuous_id.pow 2).continuousAt.continuousWithinAt (pow_ne_zero 2 (by linarith [hh.1]))
    have hri : IntervalIntegrable (fun h : ℝ => r ^ (2 * α) * h ^ (2 * α - 2)) volume δ B :=
      ContinuousOn.intervalIntegrable fun h hh => by
        rw [uIcc_of_le hδB.le] at hh
        exact continuousWithinAt_const.mul
          (Real.continuousAt_rpow_const h _ (Or.inl (by linarith [hh.1]))).continuousWithinAt
    have hmono : (∑ k ∈ S, ∫ h in δ..B,
        4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 / h ^ 2) ≤
        ∫ h in δ..B, r ^ (2 * α) * h ^ (2 * α - 2) := by
      rw [← intervalIntegral.integral_finsetSum fun k _ => hfi k]
      refine intervalIntegral.integral_mono_on hδB.le
        ((IntervalIntegrable.sum S fun k _ => hfi k).congr fun _ _ => by simp)
        hri fun h hh => ?_
      have hhp : 0 < h := hδ.trans_le hh.1
      rw [← Finset.sum_div]
      refine (div_le_div_of_nonneg_right
        (p3_fourier_shift_finset_le hr hα0 hf ⟨hhp, hh.2.trans hB.2⟩ S) (sq_nonneg h)).trans_eq ?_
      rw [Real.mul_rpow hr.le hhp.le, mul_div_assoc, Real.rpow_sub hhp, Real.rpow_two]
    have hlhs : ∀ k : ℤ,
        ∫ h in δ..B, 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 / h ^ 2 =
        2 * |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 *
          (p3_sincSqInt (|(k : ℝ)| * B / 2) - p3_sincSqInt (|(k : ℝ)| * δ / 2)) := fun k => by
      by_cases hk : k = 0
      · simp [hk]
      · set a : ℝ := |(k : ℝ)|
        have ha : 0 < a := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
        have hcg : ∫ h in δ..B,
            4 * Real.sin ((k : ℝ) * h / 2) ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 / h ^ 2 =
            a ^ 2 * ‖loopFourierCoeff r f k‖ ^ 2 * ∫ h in δ..B, p3_sincSq ((a / 2) * h) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun h hh => ?_
          rw [uIcc_of_le hδB.le] at hh
          have hh0 : h ≠ 0 := by linarith [hh.1]
          have hsn : Real.sin ((k : ℝ) * h / 2) ^ 2 = Real.sin ((a / 2) * h) ^ 2 := by
            rcases abs_cases (k : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [show (a / 2) * h = (k : ℝ) * h / 2 by simp only [a, h1]; ring]
            · rw [show (a / 2) * h = -((k : ℝ) * h / 2) by simp only [a, h1]; ring,
                Real.sin_neg, neg_sq]
          rw [hsn, p3_sincSq]; field_simp [hh0, ha.ne']; ring
        rw [hcg, intervalIntegral.integral_comp_mul_left p3_sincSq (show a / 2 ≠ 0 by positivity),
          smul_eq_mul, show a / 2 * δ = a * δ / 2 by ring, show a / 2 * B = a * B / 2 by ring,
          show ∫ u in (a * δ / 2)..(a * B / 2), p3_sincSq u =
            p3_sincSqInt (a * B / 2) - p3_sincSqInt (a * δ / 2) from
            eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
              (p3_sincSq_int _ _) (p3_sincSq_int _ _))]
        field_simp [ha.ne']
    have hrhs : ∫ h in δ..B, r ^ (2 * α) * h ^ (2 * α - 2) ≤
        r ^ (2 * α) * B ^ (2 * α - 1) / (2 * α - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith,
        notMem_uIcc_of_lt hδ (hδ.trans hδB)⟩), show 2 * α - 2 + 1 = 2 * α - 1 by ring,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hδ.le _)) h2α1.le)
        (Real.rpow_nonneg hr.le _)
    rw [Finset.sum_congr rfl fun k _ => hlhs k] at hmono
    exact hmono.trans hrhs
  have hzero : ∀ c : ℝ, 0 ≤ c →
      Tendsto (fun m : ℕ => p3_sincSqInt (c * (B / ((m : ℝ) + 2)) / 2)) atTop (nhds 0) := by
    intro c hc
    have hub : Tendsto (fun m : ℕ => (c * B / 2) * ((m : ℝ) + 2)⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).const_mul
        (c * B / 2)
    refine squeeze_zero (fun _ => p3_sincSqInt_nonneg (by positivity)) (fun _ => ?_) hub
    refine (intervalIntegral.integral_mono_on (by positivity) (p3_sincSq_int _ _)
      intervalIntegrable_const fun u _ => p3_sincSq_le_one u).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring
  refine le_of_tendsto (tendsto_finsetSum S fun k _ => by
      simpa using tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (hzero |(k : ℝ)| (abs_nonneg _))))
    (Eventually.of_forall fun m => hstep _ (by positivity) ?_)
  rw [div_lt_iff₀ (by positivity)]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma p3_enclosedArea_abs_le_tsum {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    |enclosedArea r f| ≤ Real.pi * ∑' k : ℤ, |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 := by
  have hnorm : ∀ k : ℤ, ‖(k : ℝ) * ‖loopFourierCoeff r f k‖ ^ 2‖ =
      |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 := fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖loopFourierCoeff r f k‖)]
  have hss : Summable fun k : ℤ => (k : ℝ) * ‖loopFourierCoeff r f k‖ ^ 2 :=
    Summable.of_norm_bounded (holder_fourier_summable hr hα.1 hα.2 hf) fun k => (hnorm k).le
  rw [holder_parseval_green hr hα.1 hα.2 hf, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm hss.norm).trans_eq (tsum_congr hnorm)) Real.pi_pos.le

private lemma p3_tail_tsum_le {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {B : ℝ} (hB : B ∈ Ioc 0 Real.pi) (K : ℕ) :
    2 * p3_sincSqInt ((K : ℝ) * B / 2) *
        (∑' k : ℤ, if (K : ℝ) ≤ |(k : ℝ)| then |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 else 0) ≤
      r ^ (2 * α) * B ^ (2 * α - 1) / (2 * α - 1) := by
  have hB0 : 0 < B := hB.1
  have hst : Summable fun k : ℤ =>
      if (K : ℝ) ≤ |(k : ℝ)| then |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity])
      (holder_fourier_summable hr hα.1 hα.2 hf)
  rw [← tsum_mul_left]
  refine (hst.mul_left _).tsum_le_of_sum_le fun S =>
    (Finset.sum_le_sum fun k _ => ?_).trans (p3_fourier_weighted_sinc_le hr hα hf hB S)
  by_cases hk : (K : ℝ) ≤ |(k : ℝ)|
  · rw [if_pos hk, show 2 * p3_sincSqInt ((K : ℝ) * B / 2) *
        (|(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) =
      2 * |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 * p3_sincSqInt ((K : ℝ) * B / 2) by ring]
    exact mul_le_mul_of_nonneg_left (p3_sincSqInt_mono (by gcongr)) (by positivity)
  · rw [if_neg hk, mul_zero]
    exact mul_nonneg (by positivity) (p3_sincSqInt_nonneg (by positivity))

private lemma p3_universal_upper_bound {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) :
    |enclosedArea r f| ≤
      Real.pi ^ (2 * α) * r ^ (2 * α) / (2 * sincSqConst * (2 * α - 1)) := by
  have hI : 0 < sincSqConst := p3_sincSqConst_pos
  have h2α1 : 0 < 2 * α - 1 := by linarith [hα.1]
  have htail := p3_tail_tsum_le hr hα hf ⟨Real.pi_pos, le_rfl⟩ 1
  have heq : (∑' k : ℤ,
      if ((1 : ℕ) : ℝ) ≤ |(k : ℝ)| then |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 else 0) =
      ∑' k : ℤ, |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 := tsum_congr fun k => by
    by_cases hk : k = 0
    · simp [hk]
    · rw [Nat.cast_one, if_pos (by exact_mod_cast Int.one_le_abs hk)]
  rw [heq, Nat.cast_one, one_mul] at htail
  change 2 * sincSqConst * _ ≤ _ at htail
  have hts : ∑' k : ℤ, |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 ≤
      r ^ (2 * α) * Real.pi ^ (2 * α - 1) / (2 * sincSqConst * (2 * α - 1)) := by
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ h2α1).mp htail]
  refine (p3_enclosedArea_abs_le_tsum hr hα hf).trans
    ((mul_le_mul_of_nonneg_left hts Real.pi_pos.le).trans_eq ?_)
  have hpi : Real.pi * Real.pi ^ (2 * α - 1) = Real.pi ^ (2 * α) := by
    rw [show Real.pi ^ (2 * α) = Real.pi ^ (1 + (2 * α - 1)) by congr 1; ring,
      Real.rpow_add Real.pi_pos, Real.rpow_one]
  rw [← mul_div_assoc, mul_left_comm, hpi, mul_comm]

private lemma p3_const_zero_holder {r α : ℝ} (hr : 0 < r) :
    IsHolderCurve r α (fun _ => 0) := fun x y => by
  rw [sub_self, norm_zero]; exact Real.rpow_nonneg (circlePathDist_nonneg hr.le x y) α

private lemma p3_circleMk_periodic {r : ℝ} (hr : 0 ≤ r) :
    Function.Periodic (circleMk hr) (2 * Real.pi) := fun t =>
  Subtype.ext (by simp [circleMk, circlePt, Real.cos_add_two_pi, Real.sin_add_two_pi])

private lemma p3_exists_maximizer {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
      IsHolderMaximizer r α f ∧ enclosedArea r f = maxEnclosedArea r α := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hbdd := holder_enclosedArea_bddAbove hr hα.1 hα.2
  have hmax : ∀ n : ℕ, ∃ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
      IsHolderCurve r α g ∧ maxEnclosedArea r α - ((n : ℝ) + 1)⁻¹ < enclosedArea r g := fun n => by
    obtain ⟨_, ⟨g, hg, rfl⟩, hA⟩ := exists_lt_of_lt_csSup (holder_set_nonempty r α)
      (sub_lt_self _ (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity))
    exact ⟨g, hg, hA⟩
  choose fn₀ hfn₀_h hfn₀_a using hmax
  let x₀ : circleOfRadius r := circleMk hr.le 0
  let fn : ℕ → circleOfRadius r → EuclideanSpace ℝ (Fin 2) := fun n x => fn₀ n x + -fn₀ n x₀
  have hfn_h : ∀ n : ℕ, IsHolderCurve r α (fn n) := fun n x y => by
    simpa [fn, add_sub_add_right_eq_sub] using hfn₀_h n x y
  let I := Icc (0 : ℝ) (2 * Real.pi)
  let gn : ℕ → BoundedContinuousFunction I (EuclideanSpace ℝ (Fin 2)) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t : I => fn n (circleMk hr.le t.1),
      (holder_continuous hr hα0 (hfn_h n)).comp
        ((circleMk_continuous hr.le).comp continuous_subtype_val)⟩
  have hin : ∀ (g : BoundedContinuousFunction I (EuclideanSpace ℝ (Fin 2))) (t : I),
      g ∈ range gn →
        g t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((Real.pi * r) ^ α) := by
    rintro _ t ⟨n, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, gn,
      BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, fn, ← sub_eq_add_neg]
    exact (hfn₀_h n _ x₀).trans (Real.rpow_le_rpow (circlePathDist_nonneg hr.le _ _)
      (circlePathDist_le_pi_mul hr.le _ _) hα0.le)
  have hequi : Equicontinuous fun g : range gn => (g : I → EuclideanSpace ℝ (Fin 2)) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun δ => (r * max δ 0) ^ α) ?_ _ ?_
    · have ht : Tendsto (fun δ : ℝ => r * max δ 0) (nhds 0) (nhds 0) := by
        simpa using (((continuous_id.max (continuous_const (y := (0 : ℝ)))).const_mul r).tendsto 0)
      simpa [Real.zero_rpow hα0.ne'] using ht.rpow_const (Or.inr hα0.le)
    · rintro t₁ t₂ ⟨_, n, rfl⟩
      simp only [gn, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        dist_eq_norm]
      refine (hfn_h n _ _).trans ?_
      rw [circlePathDist_circleMk hr]
      exact Real.rpow_le_rpow (mul_nonneg hr.le (arcDist_nonneg _ _))
        (mul_le_mul_of_nonneg_left ((arcDist_le_abs _ _).trans (le_max_left _ _)) hr.le) hα0.le
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ :=
    (BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) (range gn) hin
      hequi).isSeqCompact fun n => subset_closure (mem_range_self n)
  have hrep : ∀ t : ℝ, t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ) ∈ I := fun t => by
    have hT : 0 < 2 * Real.pi := by positivity
    exact ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / (2 * Real.pi)))],
      by linarith [(div_le_iff₀ hT).mp (Int.lt_floor_add_one (t / (2 * Real.pi))).le]⟩
  let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    g ⟨t - 2 * Real.pi * (⌊t / (2 * Real.pi)⌋ : ℝ), hrep t⟩
  have hGp : Function.Periodic G (2 * Real.pi) := fun t => by
    simp only [G]; congr 1; apply Subtype.ext; dsimp only
    rw [show (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 by
      field_simp [Real.pi_ne_zero], Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  let f : circleOfRadius r → EuclideanSpace ℝ (Fin 2) := loopToCircle r G
  have hpt_d : ∀ (k : ℕ) (x : circleOfRadius r), ‖fn (φ k) x - f x‖ ≤ dist (gn (φ k)) g := by
    intro k x; obtain ⟨t, rfl⟩ := circleMk_surjective hr x
    set m : ℤ := ⌊t / (2 * Real.pi)⌋
    let sI : I := ⟨t - 2 * Real.pi * (m : ℝ), hrep t⟩
    have hcmk : circleMk hr.le sI.1 = circleMk hr.le t := by
      simpa [sI, sub_eq_add_neg, mul_comm (2 * Real.pi)] using
        (p3_circleMk_periodic hr.le).int_mul (-m) t
    rw [show fn (φ k) (circleMk hr.le t) = gn (φ k) sI by simp [gn, hcmk],
      show f (circleMk hr.le t) = g sI from loopToCircle_circleMk hr hGp t, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist sI
  have hd0 : Tendsto (fun k : ℕ => dist (gn (φ k)) g) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_tend
  have hf_h : IsHolderCurve r α f := fun x y => by
    have hpt : ∀ z, Tendsto (fun k : ℕ => fn (φ k) z) atTop (nhds (f z)) := fun z =>
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (hpt_d · z) hd0)
    exact le_of_tendsto ((hpt x).sub (hpt y)).norm (Eventually.of_forall fun k => hfn_h (φ k) x y)
  have hunif : Tendsto (fun k : ℕ => sSup (range fun x => ‖fn (φ k) x - f x‖)) atTop (nhds 0) :=
    squeeze_zero (fun _ => Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _))
      (fun k => Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact hpt_d k x) dist_nonneg) hd0
  have hmax_lim : Tendsto (fun k : ℕ => enclosedArea r (fn (φ k)))
      atTop (nhds (maxEnclosedArea r α)) := by
    have hinv : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hinv)
      tendsto_const_nhds (fun k => ?_) (fun k => le_csSup hbdd ⟨_, hfn_h (φ k), rfl⟩)
    rw [enclosedArea_translate hr (fn₀ (φ k)) (-fn₀ (φ k) x₀)]; exact (hfn₀_a (φ k)).le
  have heq : enclosedArea r f = maxEnclosedArea r α := tendsto_nhds_unique
    (enclosedArea_uniform_converge hr hα.1 hα.2 (fun k => hfn_h (φ k)) hf_h hunif) hmax_lim
  exact ⟨f, ⟨hf_h, fun g' hg' => heq ▸ le_csSup hbdd ⟨g', hg', rfl⟩⟩, heq⟩

private lemma p3_sum_split_at_K {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f) (K : ℕ) :
    (∑' k : ℤ, |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2) =
      (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        if |(k : ℝ)| < (K : ℝ) then |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 else 0) +
      (∑' k : ℤ,
        if (K : ℝ) ≤ |(k : ℝ)| then |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 else 0) := by
  have hs := holder_fourier_summable hr hα.1 hα.2 hf
  have hs1 : Summable fun k : ℤ =>
      if |(k : ℝ)| < (K : ℝ) then |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs
  have hs2 : Summable fun k : ℤ =>
      if (K : ℝ) ≤ |(k : ℝ)| then |(k : ℝ)| * ‖loopFourierCoeff r f k‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hs
  rw [← tsum_eq_sum (L := .unconditional ℤ) (s := Finset.Icc (-(K : ℤ)) (K : ℤ))
      fun k hk => if_neg fun hlt => hk (by
        have h' : |k| < (K : ℤ) := by exact_mod_cast hlt
        exact Finset.mem_Icc.mpr ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2.le⟩),
    ← hs1.tsum_add hs2]
  exact tsum_congr fun k => by
    by_cases hk : |(k : ℝ)| < (K : ℝ)
    · rw [if_pos hk, if_neg (not_le.mpr hk), add_zero]
    · rw [if_neg hk, if_pos (le_of_not_gt hk), zero_add]

private lemma p3_critical_upper {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Ioo (1 / 2 : ℝ) (1 / 2 + δ),
      (2 * α - 1) * maxEnclosedArea r α ≤ (1 + ε) * r := by
  set η : ℝ := min (ε / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hev := (p3_sincSqInt_tendsto.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos Real.pi_pos))).eventually
    (Ioi_mem_nhds (show Real.pi / (2 * (1 + η)) < Real.pi / 2 by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  let K : ℕ := max K₀ 1
  have hIK : Real.pi / (2 * (1 + η)) < p3_sincSqInt ((K : ℝ) * (Real.pi / 2)) :=
    hK₀ K (le_max_left _ _)
  set CK : ℝ := Real.pi * (((2 * K + 1 : ℕ) : ℝ) * ((K : ℝ) * (Real.pi ^ 2 / 4)))
  have hunit_t : Tendsto (fun α : ℝ =>
      r ^ (2 * α) * (Real.pi ^ (2 * α - 1) * (1 + η) + (2 * α - 1) * CK))
      (nhds (1 / 2 : ℝ)) (nhds (r * (1 + η))) := by
    have hc : Continuous fun α : ℝ =>
        r ^ (2 * α) * (Real.pi ^ (2 * α - 1) * (1 + η) + (2 * α - 1) * CK) :=
      (continuous_const.rpow (continuous_const.mul continuous_id) fun _ => Or.inl hr.ne').mul
        (((continuous_const.rpow ((continuous_const.mul continuous_id).sub continuous_const)
          fun _ => Or.inl Real.pi_pos.ne').mul continuous_const).add
          (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const))
    simpa using hc.tendsto (1 / 2 : ℝ)
  obtain ⟨δ₁, hδ₁, hbd⟩ := Metric.tendsto_nhds_nhds.mp hunit_t ((1 + ε) * r - r * (1 + η))
    (by have : η ≤ ε / 4 := min_le_left _ _; nlinarith)
  refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), fun α hα => ?_⟩
  have hαI : α ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hα.1, by linarith [hα.2, min_le_right δ₁ (1 / 2)]⟩
  have h2α1 : 0 < 2 * α - 1 := by linarith [hα.1]
  have hsup : maxEnclosedArea 1 α ≤ Real.pi ^ (2 * α - 1) * (1 + η) / (2 * α - 1) + CK := by
    refine csSup_le (holder_set_nonempty 1 α) ?_
    rintro _ ⟨f, hf, rfl⟩
    have htail := p3_tail_tsum_le zero_lt_one hαI hf ⟨Real.pi_pos, le_rfl⟩ K
    rw [Real.one_rpow, one_mul, mul_div_assoc] at htail
    have hIK' : Real.pi / (1 + η) ≤ 2 * p3_sincSqInt ((K : ℝ) * (Real.pi / 2)) := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (show (0 : ℝ) < 2 * (1 + η) by positivity)).mp hIK]
    set T : ℝ := ∑' k : ℤ,
      if (K : ℝ) ≤ |(k : ℝ)| then |(k : ℝ)| * ‖loopFourierCoeff 1 f k‖ ^ 2 else 0
    have hTnn : 0 ≤ T := tsum_nonneg fun _ => by split_ifs <;> positivity
    have htail' : Real.pi * T ≤ Real.pi ^ (2 * α - 1) * (1 + η) / (2 * α - 1) := by
      have h1 := (mul_le_mul_of_nonneg_right hIK' hTnn).trans htail
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h2α1] at h1
      rw [le_div_iff₀ h2α1]; linarith
    have hcf : ∀ k : ℤ, k ≠ 0 → ‖loopFourierCoeff 1 f k‖ ^ 2 ≤ Real.pi ^ 2 / 4 := fun k hk => by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      set h : ℝ := Real.pi / |(k : ℝ)|
      have hh : h ∈ Ioc 0 Real.pi := ⟨by positivity, div_le_self Real.pi_pos.le hk1⟩
      have hf1 := p3_fourier_shift_finset_le zero_lt_one (by linarith [hα.1]) hf hh {k}
      rw [Finset.sum_singleton, one_mul] at hf1
      have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hsn : Real.sin ((k : ℝ) * h / 2) ^ 2 = 1 := by
        rcases abs_cases (k : ℝ) with ⟨ha, _⟩ | ⟨ha, _⟩
        · rw [show (k : ℝ) * h / 2 = Real.pi / 2 by simp only [h, ha]; field_simp [hkr],
            Real.sin_pi_div_two, one_pow]
        · rw [show (k : ℝ) * h / 2 = -(Real.pi / 2) by simp only [h, ha]; field_simp [hkr],
            Real.sin_neg, Real.sin_pi_div_two, neg_sq, one_pow]
      have hhp : h ^ (2 * α) ≤ Real.pi ^ 2 :=
        (Real.rpow_le_rpow hh.1.le hh.2 (by linarith [hα.1])).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
            (by linarith [hαI.2])).trans_eq (Real.rpow_two _))
      rw [hsn, mul_one] at hf1; linarith
    have hhead : Real.pi * (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        if |(k : ℝ)| < (K : ℝ) then |(k : ℝ)| * ‖loopFourierCoeff 1 f k‖ ^ 2 else 0) ≤ CK := by
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
        (g := fun _ : ℤ => (K : ℝ) * (Real.pi ^ 2 / 4)) fun k _ => ?_).trans_eq ?_)
        Real.pi_pos.le
      · split_ifs with hlt
        · by_cases hk0 : k = 0
          · simp only [hk0, Int.cast_zero, abs_zero, zero_mul]; positivity
          · exact mul_le_mul hlt.le (hcf k hk0) (sq_nonneg _) (Nat.cast_nonneg K)
        · positivity
      · rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
          show (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    have habs := p3_enclosedArea_abs_le_tsum zero_lt_one hαI hf
    rw [p3_sum_split_at_K zero_lt_one hαI hf K, mul_add] at habs
    linarith [le_abs_self (enclosedArea 1 f)]
  have h1 := mul_le_mul_of_nonneg_left hsup h2α1.le
  rw [mul_add, mul_div_cancel₀ _ h2α1.ne'] at h1
  have hcl := hbd (show dist α (1 / 2 : ℝ) < δ₁ by
    rw [Real.dist_eq, abs_of_pos (by linarith [hα.1])]; linarith [hα.2, min_le_left δ₁ (1 / 2)])
  rw [Real.dist_eq, abs_lt] at hcl
  rw [maxEnclosedArea_scale hr hαI.1 hαI.2, mul_left_comm]
  linarith [mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le (2 * α)), hcl.2]

private lemma p3_cos_and_pi_bounds :
    (∀ y ∈ Icc (0 : ℝ) 1, Real.cos y ≤ 1 - (11 / 24 : ℝ) * y ^ 2) ∧
      (3.1415 : ℝ) < Real.pi ∧ Real.pi < 3.15 ∧ Real.log 2 < 0.6932 := by
  have hcos : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := fun u hu => by
    let ψ : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
    have hd : ∀ t : ℝ, HasDerivAt ψ (Real.sin t - (t - t ^ 3 / 6)) t := fun t => by
      have h0 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      exact h0.congr_deriv (by norm_num; ring)
    have hm : MonotoneOn ψ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hd t).deriv, sub_nonneg]
        exact (Real.sin_gt_sub_cube (by simpa [interior_Ici] using ht)).le
    have h0 := hm (show (0 : ℝ) ≤ 0 from le_rfl) hu hu
    simp only [ψ, Real.cos_zero] at h0; linarith
  have hsin5 : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := fun u hu => by
    let φ : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
    have hd : ∀ t : ℝ, HasDerivAt φ (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t => by
      have h0 := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      exact h0.congr_deriv (by norm_num; ring)
    have hm : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hd t).deriv, sub_nonneg]; exact hcos t (interior_subset ht)
    have h0 := hm (show (0 : ℝ) ≤ 0 from le_rfl) hu hu
    simp only [φ, Real.sin_zero] at h0; linarith
  refine ⟨fun y hy => ?_, ?_, ?_, ?_⟩
  · nlinarith [hcos y hy.1, sq_nonneg y, mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  · by_contra hle
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.two_le_pi]) (show Real.pi / 6 ≤ 3.1415 / 6 by linarith)
    rw [Real.sin_pi_div_six] at h1; linarith [hsin5 (3.1415 / 6) (by norm_num)]
  · by_contra hge
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (show (3.15 : ℝ) / 6 ≤ Real.pi / 6 by linarith)
    rw [Real.sin_pi_div_six] at h1
    linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 3.15 / 6 by norm_num)]
  · have hexp := Real.sum_le_exp_of_nonneg (x := (0.6932 : ℝ)) (by norm_num) 7
    exact (Real.log_lt_iff_lt_exp two_pos).mpr (lt_of_lt_of_le
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) hexp)

private lemma p3_weierstrass_kernel_le {v : ℝ} (hv₁ : (1 / 8 : ℝ) ≤ v) (hv₂ : v < 8) :
    Real.sqrt v / 7 + 2 * |Real.sin (v / 2)| / Real.sqrt v + 2 / (7 * Real.sqrt v) ≤ 13 / 8 := by
  obtain ⟨hcos, hpi_lo, hpi_hi, _⟩ := p3_cos_and_pi_bounds
  set s : ℝ := Real.sqrt v
  have hv0 : 0 < v := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr hv0
  have hsq : s ^ 2 = v := Real.sq_sqrt hv0.le
  have hcomb : ∀ b : ℝ, |Real.sin (v / 2)| ≤ b → s ^ 2 + 2 + 14 * b ≤ (91 / 8 : ℝ) * s →
      s / 7 + 2 * |Real.sin (v / 2)| / s + 2 / (7 * s) ≤ 13 / 8 := fun b hb hp => by
    rw [show s / 7 + 2 * |Real.sin (v / 2)| / s + 2 / (7 * s) =
      (s ^ 2 + 2 + 14 * |Real.sin (v / 2)|) / (7 * s) by field_simp [hs0.ne']; ring,
      div_le_iff₀ (by positivity)]
    linarith
  by_cases hc1 : s ≤ 6 / 5
  · exact hcomb (s ^ 2 / 2)
      (by rw [← hsq]; exact Real.abs_sin_le_abs.trans_eq (abs_of_pos (by positivity)))
      (by nlinarith)
  · by_cases hc2 : (7 / 4 : ℝ) ≤ s
    · exact hcomb 1 (Real.abs_sin_le_one _) (by nlinarith)
    · have hsn0 : 0 ≤ Real.sin (v / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      set y : ℝ := Real.pi / 2 - s ^ 2 / 2
      have hy0 : (157 / 100 : ℝ) - s ^ 2 / 2 ≤ y := by simp only [y]; linarith
      have hyl : 0 ≤ (157 / 100 : ℝ) - s ^ 2 / 2 := by nlinarith
      have hsb : |Real.sin (v / 2)| ≤ 1 - (11 / 24 : ℝ) * ((157 / 100 : ℝ) - s ^ 2 / 2) ^ 2 := by
        rw [abs_of_nonneg hsn0, ← hsq, ← Real.cos_pi_div_two_sub]
        exact (hcos y ⟨by linarith, by simp only [y]; nlinarith⟩).trans
          (by linarith [sq_le_sq' (by linarith) hy0])
      refine hcomb _ hsb ?_
      by_cases hm : s ≤ 3 / 2
      · nlinarith [sq_nonneg (s ^ 2 - 21 / 10)]
      · nlinarith [sq_nonneg (s ^ 2 - 12 / 5)]

private noncomputable def p3_wFactor (α : ℝ) : ℝ :=
  (8 : ℝ) ^ (α - 1 / 2) * (7 * (64 : ℝ) ^ (α - 1) / (1 - (64 : ℝ) ^ (α - 1)))

private lemma p3_weierstrass_sum_le {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    (N : ℕ) {h : ℝ} (hh : h ∈ Ioc 0 Real.pi) :
    ∑ m ∈ Finset.range N,
        (64 : ℝ) ^ (-(m : ℝ) * α) * (2 * |Real.sin (((64 ^ m : ℕ) : ℝ) * h / 2)|) ≤
      p3_wFactor α * (13 / 8) * h ^ α := by
  have hh0 : 0 < h := hh.1
  set η : ℝ := α - 1 / 2
  have hη : 0 < η := sub_pos.mpr hα.1
  set q : ℝ := (64 : ℝ) ^ (α - 1)
  have hq0 : 0 < q := by positivity
  have hq_gt : (1 / 8 : ℝ) < q := by
    rw [show (1 / 8 : ℝ) = (64 : ℝ) ^ (-(1 / 2 : ℝ)) by
      rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [hα.1])
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hα.2])
  have hγ : 1 ≤ 7 * q / (1 - q) := (one_le_div (by linarith)).mpr (by linarith)
  have hρ1 : 1 ≤ p3_wFactor α :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hη.le) hγ
  have hex : ∃ k : ℕ, 8 ≤ (64 : ℝ) ^ k * h := by
    obtain ⟨k, hk⟩ := exists_nat_gt (8 / h)
    have hkp : (k : ℝ) ≤ (64 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_pow_self (n := k) (by norm_num : 1 < 64)).le
    exact ⟨k, ((div_lt_iff₀ hh0).mp hk).le.trans (mul_le_mul_of_nonneg_right hkp hh0.le)⟩
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀ : 8 ≤ (64 : ℝ) ^ k₀ * h := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero, one_mul] at hk₀; linarith [hh.2, p3_cos_and_pi_bounds.2.2.1]
  let j : ℕ := k₀ - 1
  have hj_lt : (64 : ℝ) ^ j * h < 8 :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one))
  set v : ℝ := (64 : ℝ) ^ j * h
  have hv_lo : (1 / 8 : ℝ) ≤ v := by
    have : 8 ≤ 64 * v := by
      calc (8 : ℝ) ≤ (64 : ℝ) ^ (j + 1) * h := by rwa [Nat.sub_add_cancel hk₀_pos]
        _ = 64 * v := by simp only [v, pow_succ]; ring
    linarith
  have hv0 : 0 < v := by linarith
  have hv_eta : v ^ (-η) ≤ (8 : ℝ) ^ η :=
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hv_lo (neg_nonpos.mpr hη.le)).trans_eq
      (by rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg])
  let term : ℕ → ℝ := fun m =>
    ((64 : ℝ) ^ m * h) ^ (-α) * (2 * |Real.sin ((64 : ℝ) ^ m * h / 2)|)
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hh0 α), Finset.sum_div,
    Finset.sum_congr rfl fun m (_ : m ∈ Finset.range N) => show
      (64 : ℝ) ^ (-(m : ℝ) * α) * (2 * |Real.sin (((64 ^ m : ℕ) : ℝ) * h / 2)|) / h ^ α =
        term m by
      dsimp only [term]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_right_comm,
        div_eq_mul_inv, ← Real.rpow_neg hh0.le,
        show (64 : ℝ) ^ (-(m : ℝ) * α) = ((64 : ℝ) ^ m) ^ (-α) by
          rw [← Real.rpow_natCast 64 m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64), neg_mul,
            mul_neg],
        ← Real.mul_rpow (by positivity) hh0.le]]
  have hgsub : ∀ (r₀ : ℝ), 0 ≤ r₀ → r₀ < 1 → ∀ (S : Finset ℕ) (idx : ℕ → ℕ),
      (∀ a ∈ S, ∀ b ∈ S, idx a = idx b → a = b) → (∀ a ∈ S, 1 ≤ idx a) →
      ∑ a ∈ S, r₀ ^ idx a ≤ r₀ / (1 - r₀) := fun r₀ hr₀ hr₁ S idx hinj h1 => by
    have hinj' : ∀ a ∈ S, ∀ b ∈ S, idx a - 1 = idx b - 1 → a = b := fun a ha b hb he =>
      hinj a ha b hb (by have := h1 a ha; have := h1 b hb; omega)
    rw [show ∑ a ∈ S, r₀ ^ idx a = ∑ d ∈ S.image (fun a => idx a - 1), r₀ * r₀ ^ d by
      rw [Finset.sum_image hinj']
      exact Finset.sum_congr rfl fun a ha => by
        rw [← pow_succ', Nat.sub_add_cancel (h1 a ha)], div_eq_mul_inv]
    exact sum_le_hasSum _ (fun _ _ => by positivity)
      ((hasSum_geometric_of_lt_one hr₀ hr₁).mul_left r₀)
  set Slo := (Finset.range N).filter (· < j)
  set Seq := (Finset.range N).filter (· = j)
  set Shi := (Finset.range N).filter (j < ·)
  have hlo : ∑ m ∈ Slo, term m ≤ p3_wFactor α * (Real.sqrt v / 7) := by
    have hpt : ∀ m ∈ Slo, term m ≤ (8 : ℝ) ^ η * Real.sqrt v * q ^ (j - m) := fun m hm => by
      have hmj : m < j := (Finset.mem_filter.mp hm).2
      set u : ℝ := (64 : ℝ) ^ m * h
      have hu0 : 0 < u := by positivity
      have hsn : 2 * |Real.sin (u / 2)| ≤ u := by
        linarith [Real.abs_sin_le_abs.trans_eq (abs_of_pos (half_pos hu0))]
      have hu_eq : u = v * ((64 : ℝ) ^ (-(1 : ℝ))) ^ (j - m) := by
        rw [Real.rpow_neg_one, inv_pow]; simp only [u, v]
        rw [show (64 : ℝ) ^ j = (64 : ℝ) ^ m * (64 : ℝ) ^ (j - m) by
          rw [← pow_add, Nat.add_sub_of_le hmj.le]]; field_simp
      calc term m ≤ u ^ (-α) * u := mul_le_mul_of_nonneg_left hsn (by positivity)
        _ = u ^ (1 - α) := by
            rw [show (1 - α : ℝ) = -α + 1 by ring, Real.rpow_add hu0, Real.rpow_one]
        _ = v ^ (-η) * Real.sqrt v * q ^ (j - m) := by
            rw [hu_eq, Real.mul_rpow hv0.le (by positivity), Real.sqrt_eq_rpow,
              ← Real.rpow_add hv0, show -η + 1 / 2 = 1 - α by simp only [η]; ring]
            congr 1
            rw [← Real.rpow_natCast _ (j - m), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64),
              show -(1 : ℝ) * (((j - m : ℕ) : ℝ) * (1 - α)) = (α - 1) * ((j - m : ℕ) : ℝ) by ring,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64), Real.rpow_natCast]
        _ ≤ (8 : ℝ) ^ η * Real.sqrt v * q ^ (j - m) := by gcongr
    calc ∑ m ∈ Slo, term m ≤ (8 : ℝ) ^ η * Real.sqrt v * ∑ m ∈ Slo, q ^ (j - m) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (8 : ℝ) ^ η * Real.sqrt v * (q / (1 - q)) := mul_le_mul_of_nonneg_left
          (hgsub q hq0.le hq_lt Slo (j - ·)
            (fun a ha b hb _ => by
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
            (fun a ha => by have := (Finset.mem_filter.mp ha).2; omega)) (by positivity)
      _ = p3_wFactor α * (Real.sqrt v / 7) := by unfold p3_wFactor; ring
  have heq : ∑ m ∈ Seq, term m ≤ p3_wFactor α * (2 * |Real.sin (v / 2)| / Real.sqrt v) := by
    calc ∑ m ∈ Seq, term m ≤ ∑ m ∈ ({j} : Finset ℕ), term m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => Finset.mem_singleton.mpr (Finset.mem_filter.mp hm).2)
            fun m _ _ => by dsimp only [term]; positivity
      _ = v ^ (-η) * (2 * |Real.sin (v / 2)| / Real.sqrt v) := by
          rw [Finset.sum_singleton]; dsimp only [term]
          rw [show v ^ (-α) = v ^ (-η) / Real.sqrt v by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hv0]; congr 1; simp only [η]; ring]; ring
      _ ≤ p3_wFactor α * (2 * |Real.sin (v / 2)| / Real.sqrt v) :=
          mul_le_mul_of_nonneg_right
            (hv_eta.trans (le_mul_of_one_le_right (by positivity) hγ)) (by positivity)
  have hhi : ∑ m ∈ Shi, term m ≤ p3_wFactor α * (2 / (7 * Real.sqrt v)) := by
    have hpt : ∀ m ∈ Shi, term m ≤ (2 / Real.sqrt v) * (1 / 8 : ℝ) ^ (m - j) := fun m hm => by
      have hjm : j < m := (Finset.mem_filter.mp hm).2
      set u : ℝ := (64 : ℝ) ^ m * h
      have hu_eq : u = v * (64 : ℝ) ^ (m - j) := by
        simp only [u, v, show (64 : ℝ) ^ m = (64 : ℝ) ^ j * (64 : ℝ) ^ (m - j) by
          rw [← pow_add, Nat.add_sub_of_le hjm.le]]; ring
      have hu1 : 1 ≤ u := by
        have : (64 : ℝ) ≤ (64 : ℝ) ^ (m - j) := le_self_pow₀ (by norm_num) (by omega)
        nlinarith
      have hu0 : 0 < u := by linarith
      calc term m ≤ u ^ (-α) * 2 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.abs_sin_le_one (u / 2)]) (by positivity)
        _ = u ^ (-η) * (2 / Real.sqrt u) := by
            rw [show u ^ (-α) = u ^ (-η) / Real.sqrt u by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hu0]; congr 1; simp only [η]; ring]; ring
        _ ≤ 1 * (2 / Real.sqrt u) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one_of_one_le_of_nonpos hu1 (neg_nonpos.mpr hη.le)) (by positivity)
        _ = (2 / Real.sqrt v) * (1 / 8 : ℝ) ^ (m - j) := by
            rw [one_mul, hu_eq, Real.sqrt_mul hv0.le,
              show (64 : ℝ) ^ (m - j) = ((8 : ℝ) ^ (m - j)) ^ 2 by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num,
              Real.sqrt_sq (by positivity), one_div, inv_pow]; ring
    have hs8 : ∑ m ∈ Shi, (1 / 8 : ℝ) ^ (m - j) ≤ 1 / 7 :=
      (hgsub (1 / 8) (by norm_num) (by norm_num) Shi (· - j)
        (fun a ha b hb _ => by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
        (fun a ha => by have := (Finset.mem_filter.mp ha).2; omega)).trans_eq (by norm_num)
    calc ∑ m ∈ Shi, term m ≤ (2 / Real.sqrt v) * (1 / 7) := by
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs8 (by positivity)
      _ ≤ p3_wFactor α * (2 / (7 * Real.sqrt v)) := by
          rw [show (2 / Real.sqrt v) * (1 / 7) = 1 * (2 / (7 * Real.sqrt v)) by ring]
          exact mul_le_mul_of_nonneg_right hρ1 (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· < j) term,
    show (Finset.range N).filter (fun m => ¬m < j) = Seq ∪ Shi by
      ext m; simp only [Seq, Shi, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le (le_of_not_gt h2)).imp
        (fun he => ⟨h1, he.symm⟩) (fun hl => ⟨h1, hl⟩),
        fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩,
    Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega), ← add_assoc]
  linarith [mul_le_mul_of_nonneg_left (p3_weierstrass_kernel_le hv_lo hj_lt)
    (show 0 ≤ p3_wFactor α by linarith)]

private lemma p3_exp_int_periodic (k : ℤ) :
    Function.Periodic (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (2 * Real.pi) :=
  fun t => by
    dsimp only
    rw [show Complex.I * (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) * (t : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma p3_integral_exp_int (k : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, Complex.real_smul]
  · rw [if_neg hk]
    set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hd : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t :=
      fun t _ => by
        simpa [mul_div_cancel_right₀ _ hc] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _),
      show Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = Complex.exp (c * ((0 : ℝ) : ℂ)) by
        simpa [c] using p3_exp_int_periodic k 0, sub_self]

private lemma p3_critical_lower {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Ioo (1 / 2 : ℝ) (1 / 2 + δ),
      (2 / 7 : ℝ) * r < (2 * α - 1) * maxEnclosedArea r α := by
  have hunit : ∀ α ∈ Ioo (1 / 2 : ℝ) 1,
      Real.pi / ((p3_wFactor α * (13 / 8)) ^ 2 * (6 * Real.log 2)) ≤
        (2 * α - 1) * maxEnclosedArea 1 α := fun α hα => by
    have hα0 : 0 < α := by linarith [hα.1]
    have h2α1 : 0 < 2 * α - 1 := by linarith [hα.1]
    have hql : (64 : ℝ) ^ (α - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hα.2])
    have hρp : 0 < p3_wFactor α := mul_pos (by positivity) (div_pos (by positivity) (by linarith))
    set c : ℝ := (p3_wFactor α * (13 / 8))⁻¹
    have hcp : 0 < c := by positivity
    set q : ℝ := (64 : ℝ) ^ (1 - 2 * α)
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hα.1])
    have hfin : ∀ N : ℕ, Real.pi * c ^ 2 * ∑ m ∈ Finset.range N, q ^ m ≤ maxEnclosedArea 1 α := by
      intro N
      let a : ℕ → ℝ := fun m => c * (64 : ℝ) ^ (-(m : ℝ) * α)
      let e : ℕ → ℝ → ℂ := fun m t => Complex.exp (Complex.I * ((64 ^ m : ℕ) : ℂ) * (t : ℂ))
      let F : ℝ → ℂ := fun t => ∑ m ∈ Finset.range N, (a m : ℂ) * e m t
      let F' : ℝ → ℂ := fun t =>
        ∑ m ∈ Finset.range N, (a m : ℂ) * (Complex.I * ((64 ^ m : ℕ) : ℂ)) * e m t
      have hper : Function.Periodic F (2 * Real.pi) := fun t =>
        Finset.sum_congr rfl fun m _ => by
          simp only [e]; congr 1; simpa using p3_exp_int_periodic (64 ^ m : ℕ) t
      let f := complexLoopToCircle 1 F
      have hfF := complexLoopToCircle_circleMk zero_lt_one hper
      have hfh : IsHolderCurve 1 α f := by
        rw [isHolderCurve_iff_shift zero_lt_one hα0]
        intro t h hh
        rw [← toComplexVec_norm, toComplexVec_sub, hfF (t + h), hfF t, one_mul,
          show F (t + h) - F t = ∑ m ∈ Finset.range N, (a m : ℂ) * e m t *
            (Complex.exp (Complex.I * ((((64 ^ m : ℕ) : ℝ) * h : ℝ) : ℂ)) - 1) by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
            have : e m (t + h) =
                e m t * Complex.exp (Complex.I * ((((64 ^ m : ℕ) : ℝ) * h : ℝ) : ℂ)) := by
              simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring
            rw [this]; ring]
        refine (norm_sum_le _ _).trans ?_
        have htm : ∀ m : ℕ, ‖(a m : ℂ) * e m t *
            (Complex.exp (Complex.I * ((((64 ^ m : ℕ) : ℝ) * h : ℝ) : ℂ)) - 1)‖ =
            c * ((64 : ℝ) ^ (-(m : ℝ) * α) * (2 * |Real.sin (((64 ^ m : ℕ) : ℝ) * h / 2)|)) := by
          intro m
          have he1 : ‖e m t‖ = 1 := by
            simp only [e, show Complex.I * ((64 ^ m : ℕ) : ℂ) * (t : ℂ) =
              ((((64 ^ m : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [norm_mul, norm_mul, he1, mul_one, p3_norm_exp_sub_one, Complex.norm_real,
            Real.norm_of_nonneg (by dsimp only [a]; positivity)]
          dsimp only [a]; ring
        simp_rw [htm, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (p3_weierstrass_sum_le hα N hh) hcp.le).trans_eq
          (inv_mul_cancel_left₀ (by positivity) _)
      have he_c : ∀ m : ℕ, Continuous (e m) := fun _ =>
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hFc : Continuous F := continuous_finsetSum _ fun m _ => continuous_const.mul (he_c m)
      have hF'c : Continuous F' := continuous_finsetSum _ fun m _ => continuous_const.mul (he_c m)
      have hFd : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => HasDerivAt.fun_sum fun m _ =>
        ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (Complex.I * ((64 ^ m : ℕ) : ℂ))).cexp).const_mul (a m : ℂ)).congr_deriv
          (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; dsimp [e]; ring)
      have harea := c1_loop_enclosedArea zero_lt_one hα.1 hα.2 hfh hfF hF'c hFd
      have him : (∫ t in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (F t) * F' t).im) =
          (∫ t in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (F t) * F' t).im :=
        Complex.imCLM.intervalIntegral_comp_comm (f := fun t => starRingEnd ℂ (F t) * F' t)
          (((continuous_star.comp hFc).mul hF'c).intervalIntegrable _ _)
      let g2 : ℕ → ℕ → ℝ → ℂ := fun m₁ m₂ t =>
        ((a m₁ * a m₂ * ((64 ^ m₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I * Complex.exp
          (Complex.I * ((((64 ^ m₂ : ℕ) : ℤ) - ((64 ^ m₁ : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))
      have hg2c : ∀ m₁ m₂, Continuous (g2 m₁ m₂) := fun _ _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      have hexp : ∀ t : ℝ, starRingEnd ℂ (F t) * F' t =
          ∑ m₁ ∈ Finset.range N, ∑ m₂ ∈ Finset.range N, g2 m₁ m₂ t := fun t => by
        simp only [F, F', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        have hce : starRingEnd ℂ (e m₁ t) * e m₂ t = Complex.exp
            (Complex.I * ((((64 ^ m₂ : ℕ) : ℤ) - ((64 ^ m₁ : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          simp only [e, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
            Complex.conj_natCast, Complex.conj_ofReal]
          congr 1; push_cast; ring
        dsimp only [g2]; rw [← hce, map_mul, Complex.conj_ofReal]; push_cast; ring
      have heval : (∫ t in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (F t) * F' t) =
          ∑ m₁ ∈ Finset.range N, ((2 * Real.pi * c ^ 2 * q ^ m₁ : ℝ) : ℂ) * Complex.I := by
        simp_rw [hexp]
        rw [intervalIntegral.integral_finsetSum fun m₁ _ =>
          (continuous_finsetSum _ fun m₂ _ => hg2c m₁ m₂).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
        rw [intervalIntegral.integral_finsetSum fun m₂ _ => (hg2c m₁ m₂).intervalIntegrable _ _]
        have ht : ∀ m₂ : ℕ, ∫ t in (0 : ℝ)..(2 * Real.pi), g2 m₁ m₂ t =
            if m₂ = m₁ then ((2 * Real.pi * c ^ 2 * q ^ m₁ : ℝ) : ℂ) * Complex.I else 0 := by
          intro m₂
          simp only [g2, intervalIntegral.integral_const_mul, p3_integral_exp_int]
          have hiff : ((64 ^ m₂ : ℕ) : ℤ) - ((64 ^ m₁ : ℕ) : ℤ) = 0 ↔ m₂ = m₁ :=
            sub_eq_zero.trans (Int.natCast_inj.trans
              (Nat.pow_right_injective (by norm_num : 2 ≤ 64)).eq_iff)
          by_cases hm : m₂ = m₁
          · rw [if_pos (hiff.mpr hm), if_pos hm, hm]
            have hqm : a m₁ * a m₁ * ((64 ^ m₁ : ℕ) : ℝ) * (2 * Real.pi) =
                2 * Real.pi * c ^ 2 * q ^ m₁ := by
              have hp : q ^ m₁ =
                  (64 : ℝ) ^ (-(m₁ : ℝ) * α) * (64 : ℝ) ^ (-(m₁ : ℝ) * α) * (64 : ℝ) ^ m₁ := by
                simp only [q, ← Real.rpow_natCast _ m₁,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 64)]
                congr 1; ring
              simp only [a, hp, Nat.cast_pow, Nat.cast_ofNat]; ring
            rw [← hqm]; push_cast; ring
          · rw [if_neg (mt hiff.mp hm), if_neg hm, mul_zero]
        simp_rw [ht]; rw [Finset.sum_ite_eq', if_pos hm₁]
      rw [him, heval, ← Finset.sum_mul, ← Complex.ofReal_sum, Complex.mul_I_im,
        Complex.ofReal_re, ← Finset.mul_sum] at harea
      have ha_eq : enclosedArea 1 f = Real.pi * c ^ 2 * ∑ m ∈ Finset.range N, q ^ m := by linarith
      exact ha_eq ▸ le_csSup (holder_enclosedArea_bddAbove zero_lt_one hα.1 hα.2) ⟨f, hfh, rfl⟩
    have hlim : Real.pi * c ^ 2 / (1 - q) ≤ maxEnclosedArea 1 α :=
      div_eq_mul_inv (Real.pi * c ^ 2) (1 - q) ▸ le_of_tendsto
        ((hasSum_geometric_of_lt_one (by positivity) hq1).tendsto_sum_nat.const_mul _)
        (Eventually.of_forall hfin)
    have h1q : 1 - q ≤ (2 * α - 1) * (6 * Real.log 2) := by
      have hqe : q = Real.exp (-((2 * α - 1) * (6 * Real.log 2))) := by
        rw [show q = Real.exp (Real.log 64 * (1 - 2 * α)) from
          Real.rpow_def_of_pos (by norm_num) _,
          show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
        congr 1; ring
      have hexp := Real.add_one_le_exp (-((2 * α - 1) * (6 * Real.log 2)))
      rw [← hqe] at hexp; linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc Real.pi / ((p3_wFactor α * (13 / 8)) ^ 2 * (6 * Real.log 2))
        = (2 * α - 1) * (Real.pi * c ^ 2 / ((2 * α - 1) * (6 * Real.log 2))) := by
          simp only [c, inv_pow]; field_simp [h2α1.ne', hl2.ne', hρp.ne']
      _ ≤ (2 * α - 1) * (Real.pi * c ^ 2 / (1 - q)) := by gcongr
      _ ≤ (2 * α - 1) * maxEnclosedArea 1 α := mul_le_mul_of_nonneg_left hlim h2α1.le
  obtain ⟨_, hpi_lo, _, hlog2_hi⟩ := p3_cos_and_pi_bounds
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := r * (Real.pi / ((13 / 8 : ℝ) ^ 2 * (6 * Real.log 2)))
  have hL : (2 / 7 : ℝ) * r < L := by
    have hcL : (2 / 7 : ℝ) < Real.pi / ((13 / 8 : ℝ) ^ 2 * (6 * Real.log 2)) :=
      (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    simpa only [L, mul_comm r] using mul_lt_mul_of_pos_right hcL hr
  have hρt : Tendsto p3_wFactor (nhds (1 / 2 : ℝ)) (nhds 1) := by
    have h1 : Tendsto (fun α : ℝ => (8 : ℝ) ^ (α - 1 / 2)) (nhds (1 / 2 : ℝ)) (nhds 1) := by
      have hc : Continuous fun α : ℝ => (8 : ℝ) ^ (α - 1 / 2) :=
        continuous_const.rpow (continuous_id.sub continuous_const) fun _ => Or.inl (by norm_num)
      simpa using hc.tendsto (1 / 2 : ℝ)
    have h2 : Tendsto (fun α : ℝ => (64 : ℝ) ^ (α - 1)) (nhds (1 / 2 : ℝ)) (nhds (1 / 8)) := by
      have hc : Continuous fun α : ℝ => (64 : ℝ) ^ (α - 1) :=
        continuous_const.rpow (continuous_id.sub continuous_const) fun _ => Or.inl (by norm_num)
      have hv : (64 : ℝ) ^ ((1 / 2 : ℝ) - 1) = 1 / 8 := by
        rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
      have h2' := hc.tendsto (1 / 2 : ℝ); rwa [hv] at h2'
    have h3 : Tendsto (fun α : ℝ => 7 * (64 : ℝ) ^ (α - 1) / (1 - (64 : ℝ) ^ (α - 1)))
        (nhds (1 / 2 : ℝ)) (nhds 1) := by
      have h3' := (h2.const_mul 7).div ((tendsto_const_nhds (x := (1 : ℝ))).sub h2) (by norm_num)
      rwa [show 7 * (1 / 8 : ℝ) / (1 - 1 / 8) = 1 by norm_num] at h3'
    unfold p3_wFactor; simpa using h1.mul h3
  have hrt : Tendsto (fun α : ℝ => r ^ (2 * α)) (nhds (1 / 2 : ℝ)) (nhds r) := by
    have hc : Continuous fun α : ℝ => r ^ (2 * α) :=
      continuous_const.rpow (continuous_const.mul continuous_id) fun _ => Or.inl hr.ne'
    simpa using hc.tendsto (1 / 2 : ℝ)
  have htot : Tendsto (fun α : ℝ =>
      r ^ (2 * α) * (Real.pi / ((p3_wFactor α * (13 / 8)) ^ 2 * (6 * Real.log 2))))
      (nhds (1 / 2 : ℝ)) (nhds L) :=
    hrt.mul (tendsto_const_nhds.div
      (by simpa [one_mul] using ((hρt.mul_const (13 / 8 : ℝ)).pow 2).mul_const (6 * Real.log 2))
      (by positivity))
  obtain ⟨δ₁, hδ₁, hbd⟩ := Metric.tendsto_nhds_nhds.mp htot (L - (2 / 7 : ℝ) * r) (sub_pos.mpr hL)
  refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), fun α hα => ?_⟩
  have hαI : α ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hα.1, by linarith [hα.2, min_le_right δ₁ (1 / 2)]⟩
  have hcl := hbd (show dist α (1 / 2 : ℝ) < δ₁ by
    rw [Real.dist_eq, abs_of_pos (by linarith [hα.1])]; linarith [hα.2, min_le_left δ₁ (1 / 2)])
  rw [Real.dist_eq, abs_lt] at hcl
  rw [maxEnclosedArea_scale hr hαI.1 hαI.2, mul_left_comm]
  linarith [mul_le_mul_of_nonneg_left (hunit α hαI) (Real.rpow_nonneg hr.le (2 * α)), hcl.1]

private lemma p3_limit_one_bounds {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {K : ℕ} (hK : 2 ≤ K) {η : ℝ} (hη0 : 0 < η) (hηK : (K : ℝ) * η ≤ 2) :
    Real.pi ^ (2 * α - 1) ≤ maxEnclosedArea 1 α ∧
      maxEnclosedArea 1 α ≤ Real.pi * (η ^ (2 * α - 2) / (1 - ((K : ℝ) * η) ^ 2 / 16) ^ 2 +
        (Real.pi / (K : ℝ)) ^ (2 * α - 1) / (2 * sincSqConst * (2 * α - 1))) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have h2α1 : 0 < 2 * α - 1 := by linarith [hα.1]
  constructor
  · set R : ℝ := Real.pi ^ (α - 1)
    have hR : 0 < R := by positivity
    let F : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    let F' : ℝ → ℂ := fun t => (R : ℂ) * Complex.I * Complex.exp (Complex.I * (t : ℂ))
    have hper : Function.Periodic F (2 * Real.pi) := fun t => by
      simp only [F]; congr 1; simpa using p3_exp_int_periodic 1 t
    let f := complexLoopToCircle 1 F
    have hfF := complexLoopToCircle_circleMk zero_lt_one hper
    have hfh : IsHolderCurve 1 α f := by
      rw [isHolderCurve_iff_shift zero_lt_one hα0]
      intro t h hh
      have hh0 : 0 < h := hh.1
      rw [← toComplexVec_norm, toComplexVec_sub, hfF (t + h), hfF t, one_mul,
        show F (t + h) - F t = (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * (h : ℂ)) - 1) by
          simp only [F]; push_cast
          rw [mul_add, Complex.exp_add, mul_comm Complex.I (t : ℂ), mul_sub, mul_one, mul_assoc],
        norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hR.le, p3_norm_exp_sub_one]
      have hsn : 2 * |Real.sin (h / 2)| ≤ h := by
        linarith [Real.abs_sin_le_abs.trans_eq (abs_of_pos (half_pos hh0))]
      calc R * (2 * |Real.sin (h / 2)|) ≤ R * h := mul_le_mul_of_nonneg_left hsn hR.le
        _ = R * h ^ (1 - α) * h ^ α := by
            rw [mul_assoc, ← Real.rpow_add hh0, sub_add_cancel, Real.rpow_one]
        _ ≤ R * Real.pi ^ (1 - α) * h ^ α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hh0.le hh.2 (by linarith [hα.2])) hR.le) (by positivity)
        _ = h ^ α := by
            simp only [R, ← Real.rpow_add Real.pi_pos, sub_add_sub_cancel', sub_self,
              Real.rpow_zero, one_mul]
    have hF'c : Continuous F' := continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hFd : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t =>
      ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp).const_mul
        (R : ℂ)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; dsimp only [F']; ring)
    have harea := c1_loop_enclosedArea zero_lt_one hα.1 hα.2 hfh hfF hF'c hFd
    have him : ∀ t : ℝ, (starRingEnd ℂ (F t) * F' t).im = R ^ 2 := fun t => by
      have hn : starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) *
          Complex.exp (Complex.I * (t : ℂ)) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
      have ha : starRingEnd ℂ (F t) * F' t = (((R ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (Complex.exp (Complex.I * (t : ℂ))) *
            Complex.exp (Complex.I * (t : ℂ)))) * Complex.I := by
        simp only [F, F', map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [ha, hn, mul_one, Complex.mul_I_im, Complex.ofReal_re]
    simp_rw [him, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at harea
    have heq : enclosedArea 1 f = Real.pi ^ (2 * α - 1) := by
      have : Real.pi * R ^ 2 = Real.pi ^ (2 * α - 1) := by
        simp only [R, ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le, Nat.cast_ofNat]
        rw [show Real.pi ^ (2 * α - 1) = Real.pi ^ (1 + (α - 1) * 2) by congr 1; ring,
          Real.rpow_add Real.pi_pos, Real.rpow_one]
      linarith
    exact heq ▸ le_csSup (holder_enclosedArea_bddAbove zero_lt_one hα.1 hα.2) ⟨f, hfh, rfl⟩
  · have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hI : 0 < sincSqConst := p3_sincSqConst_pos
    have hfac : 0 < 1 - ((K : ℝ) * η) ^ 2 / 16 := by nlinarith [mul_pos hKp hη0]
    have hη_pi : η ≤ Real.pi := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith [Real.two_le_pi]
    refine csSup_le (holder_set_nonempty 1 α) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have htail := p3_tail_tsum_le zero_lt_one hα hf
      ⟨by positivity, div_le_self Real.pi_pos.le hK1⟩ K
    rw [show (K : ℝ) * (Real.pi / (K : ℝ)) / 2 = Real.pi / 2 by field_simp [hKp.ne'],
      Real.one_rpow, one_mul] at htail
    change 2 * sincSqConst * _ ≤ _ at htail
    have htail' : (∑' k : ℤ,
        if (K : ℝ) ≤ |(k : ℝ)| then |(k : ℝ)| * ‖loopFourierCoeff 1 f k‖ ^ 2 else 0) ≤
        (Real.pi / (K : ℝ)) ^ (2 * α - 1) / (2 * sincSqConst * (2 * α - 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ h2α1).mp htail]
    have hsh := p3_fourier_shift_finset_le zero_lt_one hα0 hf ⟨hη0, hη_pi⟩
      (Finset.Icc (-(K : ℤ)) (K : ℤ))
    rw [one_mul] at hsh
    set d : ℝ := η ^ 2 * (1 - ((K : ℝ) * η) ^ 2 / 16) ^ 2
    have hhead : (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        if |(k : ℝ)| < (K : ℝ) then |(k : ℝ)| * ‖loopFourierCoeff 1 f k‖ ^ 2 else 0) ≤
        η ^ (2 * α - 2) / (1 - ((K : ℝ) * η) ^ 2 / 16) ^ 2 := by
      have htm : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          d * (if |(k : ℝ)| < (K : ℝ) then |(k : ℝ)| * ‖loopFourierCoeff 1 f k‖ ^ 2 else 0) ≤
          4 * Real.sin ((k : ℝ) * η / 2) ^ 2 * ‖loopFourierCoeff 1 f k‖ ^ 2 := fun k _ => by
        split_ifs with hlt
        · by_cases hk0 : k = 0
          · simp [hk0]
          · have ha1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
            set a : ℝ := |(k : ℝ)|
            set x : ℝ := a * η / 2
            have hx0 : 0 < x := by positivity
            have hx2 : x ^ 2 ≤ ((K : ℝ) * η) ^ 2 / 4 := by
              have : x ≤ (K : ℝ) * η / 2 := by simp only [x]; gcongr
              nlinarith
            have hsn : x * (1 - ((K : ℝ) * η) ^ 2 / 16) ≤ Real.sin x := by
              nlinarith [Real.sin_gt_sub_cube hx0, mul_le_mul_of_nonneg_left hx2 hx0.le]
            have hsnsq : Real.sin ((k : ℝ) * η / 2) ^ 2 = Real.sin x ^ 2 := by
              rcases abs_cases (k : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
              · simp [x, a, h1]
              · rw [show x = -((k : ℝ) * η / 2) by simp only [x, a, h1]; ring,
                  Real.sin_neg, neg_sq]
            rw [hsnsq, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hsq := sq_le_sq' (by nlinarith) hsn
            have hda : d * a ≤ d * a ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
            have h4 : d * a ^ 2 = 4 * (x * (1 - ((K : ℝ) * η) ^ 2 / 16)) ^ 2 := by
              simp only [d, x]; ring
            linarith
        · rw [mul_zero]; positivity
      have hs := (Finset.sum_le_sum htm).trans hsh
      rw [← Finset.mul_sum] at hs
      rw [le_div_iff₀ (sq_pos_of_pos hfac),
        show η ^ (2 * α - 2) = η ^ (2 * α) / η ^ 2 by rw [Real.rpow_sub hη0, Real.rpow_two],
        le_div_iff₀ (sq_pos_of_pos hη0)]
      simpa only [d, mul_assoc, mul_left_comm, mul_comm] using hs
    have habs := p3_enclosedArea_abs_le_tsum zero_lt_one hα hf
    rw [p3_sum_split_at_K zero_lt_one hα hf K] at habs
    exact (le_abs_self _).trans
      (habs.trans (mul_le_mul_of_nonneg_left (add_le_add hhead htail') Real.pi_pos.le))

private lemma p3_limit_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun α => maxEnclosedArea r α) (nhdsWithin 1 (Iio 1)) (nhds (Real.pi * r ^ 2)) := by
  have hunit : Tendsto (fun α => maxEnclosedArea 1 α) (nhdsWithin 1 (Iio 1)) (nhds Real.pi) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hI : 0 < sincSqConst := p3_sincSqConst_pos
    have hlo : ∀ᶠ α : ℝ in nhdsWithin 1 (Iio 1), Real.pi - ε < Real.pi ^ (2 * α - 1) := by
      have ht : Tendsto (fun α : ℝ => Real.pi ^ (2 * α - 1)) (nhds 1) (nhds Real.pi) := by
        have hc : Continuous fun α : ℝ => Real.pi ^ (2 * α - 1) :=
          continuous_const.rpow ((continuous_const.mul continuous_id).sub continuous_const)
            fun _ => Or.inl Real.pi_pos.ne'
        have h0 := hc.tendsto 1; norm_num at h0; exact h0
      exact (ht.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by linarith))
    set ε₁ : ℝ := ε / (3 * Real.pi)
    have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.pi / (2 * sincSqConst * ε₁))
    let K : ℕ := max K₀ 2
    have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKs : Real.pi / (2 * sincSqConst * (K : ℝ)) < ε₁ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left K₀ 2
      linarith [(div_lt_iff₀ (by positivity)).mp hK₀,
        mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * sincSqConst * ε₁ by positivity)]
    have hrt : Tendsto (fun u : ℝ => 1 / (1 - u ^ 2 / 16) ^ 2) (nhds 0) (nhds 1) := by
      have hc : Continuous fun u : ℝ => (1 - u ^ 2 / 16) ^ 2 :=
        (continuous_const.sub ((continuous_id.pow 2).div_const 16)).pow 2
      have h0 : Tendsto (fun u : ℝ => (1 - u ^ 2 / 16) ^ 2) (nhds 0) (nhds 1) := by
        simpa using hc.tendsto 0
      have h1 := h0.inv₀ one_ne_zero
      rw [inv_one] at h1
      exact h1.congr fun _ => inv_eq_one_div _
    obtain ⟨δu, hδu, hδub⟩ := Metric.tendsto_nhds_nhds.mp hrt ε₁ hε₁
    set u : ℝ := min (δu / 2) 1
    have hu0 : 0 < u := lt_min (half_pos hδu) zero_lt_one
    have hur : 1 / (1 - u ^ 2 / 16) ^ 2 < 1 + ε₁ := by
      have hc := hδub (show dist u 0 < δu by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu0]; linarith [min_le_left (δu / 2) 1])
      rw [Real.dist_eq, abs_lt] at hc; linarith [hc.2]
    set η : ℝ := u / (K : ℝ)
    have hη0 : 0 < η := div_pos hu0 hKp
    have hKη : (K : ℝ) * η = u := mul_div_cancel₀ u hKp.ne'
    set Lup : ℝ := Real.pi * (1 / (1 - u ^ 2 / 16) ^ 2 + (Real.pi / (K : ℝ)) / (2 * sincSqConst))
    have hLup : Lup < Real.pi + ε := by
      have h1 : Lup < Real.pi * (1 + 2 * ε₁) := by
        simp only [Lup, div_div, mul_comm (K : ℝ)]; nlinarith [Real.pi_pos]
      have h2 : Real.pi * (1 + 2 * ε₁) = Real.pi + (2 / 3 : ℝ) * ε := by
        simp only [ε₁]; field_simp [Real.pi_ne_zero]
      linarith
    have hhi_t : Tendsto (fun α : ℝ =>
        Real.pi * (η ^ (2 * α - 2) / (1 - u ^ 2 / 16) ^ 2 +
          (Real.pi / (K : ℝ)) ^ (2 * α - 1) / (2 * sincSqConst * (2 * α - 1))))
        (nhds 1) (nhds Lup) := by
      have h1 : Tendsto (fun α : ℝ => η ^ (2 * α - 2)) (nhds 1) (nhds 1) := by
        have hc : Continuous fun α : ℝ => η ^ (2 * α - 2) :=
          continuous_const.rpow ((continuous_const.mul continuous_id).sub continuous_const)
            fun _ => Or.inl hη0.ne'
        have h0 := hc.tendsto 1; norm_num at h0; exact h0
      have h2 : Tendsto (fun α : ℝ => (Real.pi / (K : ℝ)) ^ (2 * α - 1))
          (nhds 1) (nhds (Real.pi / (K : ℝ))) := by
        have hc : Continuous fun α : ℝ => (Real.pi / (K : ℝ)) ^ (2 * α - 1) :=
          continuous_const.rpow ((continuous_const.mul continuous_id).sub continuous_const)
            fun _ => Or.inl (div_pos Real.pi_pos hKp).ne'
        have h0 := hc.tendsto 1; norm_num at h0; exact h0
      have h3 : Tendsto (fun α : ℝ => 2 * sincSqConst * (2 * α - 1))
          (nhds 1) (nhds (2 * sincSqConst)) := by
        have hc : Continuous fun α : ℝ => 2 * sincSqConst * (2 * α - 1) :=
          continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
        have h0 := hc.tendsto 1; norm_num at h0; exact h0
      exact ((h1.div_const _).add (h2.div h3 (by positivity))).const_mul Real.pi
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1), hlo,
      (hhi_t.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hLup)] with α hα h1 h2
    obtain ⟨hb1, hb2⟩ := p3_limit_one_bounds hα (le_max_right K₀ 2) hη0
      (by rw [hKη]; linarith [min_le_right (δu / 2) 1])
    rw [hKη] at hb2; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hrt : Tendsto (fun α : ℝ => r ^ (2 * α)) (nhdsWithin 1 (Iio 1)) (nhds (r ^ 2)) := by
    have hc : Continuous fun α : ℝ => r ^ (2 * α) :=
      continuous_const.rpow (continuous_const.mul continuous_id) fun _ => Or.inl hr.ne'
    simpa [Real.rpow_two] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine (mul_comm Real.pi (r ^ 2) ▸ hrt.mul hunit).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with α hα
  exact (maxEnclosedArea_scale hr hα.1 hα.2).symm

/-- Global quantitative bounds, existence of maximizers, and sharp endpoint asymptotics for the
planar Hölder isoperimetric problem:
1. `sincSqConst > 0`, and every `α`-Hölder curve `f : S_r → ℝ²` with `r > 0` and `α ∈ (1/2, 1)`
   satisfies `|enclosedArea r f| ≤ π ^ (2α) * r ^ (2α) / (2 * sincSqConst * (2α - 1))`;
2. for every `r > 0` and `α ∈ (1/2, 1)`, the supremum `maxEnclosedArea r α` is attained by a global
   maximizer `f : S_r → ℝ²`;
3. as `α → (1/2)⁺`, `(2α - 1) * maxEnclosedArea r α` has upper limit at most `r` and strict
   asymptotic lower bound `(2/7) * r`;
4. as `α → 1⁻`, `maxEnclosedArea r α` converges to the classical planar isoperimetric value
   `π * r²`. -/
theorem holder_isoperimetric_bounds_and_attainment :
    (0 < sincSqConst ∧
      ∀ (r : ℝ), 0 < r → ∀ α ∈ Set.Ioo (1 / 2 : ℝ) 1,
        ∀ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2), IsHolderCurve r α f →
          |enclosedArea r f| ≤
            Real.pi ^ (2 * α) * r ^ (2 * α) / (2 * sincSqConst * (2 * α - 1))) ∧
    (∀ (r : ℝ), 0 < r → ∀ α ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
        IsHolderMaximizer r α f ∧ enclosedArea r f = maxEnclosedArea r α) ∧
    (∀ (r : ℝ), 0 < r →
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ α ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + δ),
          (2 * α - 1) * maxEnclosedArea r α ≤ (1 + ε) * r) ∧
      (∃ δ : ℝ, 0 < δ ∧
        ∀ α ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + δ),
          (2 / 7 : ℝ) * r < (2 * α - 1) * maxEnclosedArea r α)) ∧
    (∀ (r : ℝ), 0 < r →
      Filter.Tendsto (fun α => maxEnclosedArea r α)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.pi * r ^ 2))) :=
  ⟨⟨p3_sincSqConst_pos, fun _ hr _ hα _ hf => p3_universal_upper_bound hr hα hf⟩,
    fun _ hr _ hα => p3_exists_maximizer hr hα,
    fun _ hr => ⟨fun _ hε => p3_critical_upper hr hε, p3_critical_lower hr⟩,
    fun _ hr => p3_limit_one hr⟩

private noncomputable def p3_cosBump (t₀ η t : ℝ) : ℝ :=
  max 0 (Real.cos (t - t₀) - Real.cos (η / 2)) ^ 2

private noncomputable def p3_cosBumpD (t₀ η t : ℝ) : ℝ :=
  -(2 * max 0 (Real.cos (t - t₀) - Real.cos (η / 2)) * Real.sin (t - t₀))

private lemma p3_perBump_props {η : ℝ} (hη0 : 0 < η) (hη_pi : η ≤ Real.pi / 4) (t₀ : ℝ) :
    Function.Periodic (p3_cosBump t₀ η) (2 * Real.pi) ∧ Continuous (p3_cosBumpD t₀ η) ∧
      (∀ t : ℝ, HasDerivAt (p3_cosBump t₀ η) (p3_cosBumpD t₀ η t) t) ∧
      (∀ t : ℝ, 0 ≤ p3_cosBump t₀ η t ∧ p3_cosBump t₀ η t ≤ 1) ∧
      (∀ a b : ℝ, |p3_cosBump t₀ η a - p3_cosBump t₀ η b| ≤ 2 * |a - b|) ∧
      (∀ t : ℝ, p3_cosBump t₀ η t ≠ 0 →
        ∃ k : ℤ, t - 2 * Real.pi * (k : ℝ) ∈ Ioo (t₀ - η / 2) (t₀ + η / 2)) ∧
      0 < ∫ t in (0 : ℝ)..(2 * Real.pi), p3_cosBump t₀ η t ^ 2 := by
  have hpos_sq : ∀ u : ℝ, HasDerivAt (fun s : ℝ => max (0 : ℝ) s ^ 2) (2 * max 0 u) u := fun u => by
    rcases lt_trichotomy 0 u with hu | rfl | hu
    · exact ((hasDerivAt_pow 2 u).congr_deriv
        (by rw [max_eq_right hu.le]; ring)).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hu) fun s hs => by dsimp only; rw [max_eq_right hs.le])
    · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      simp only [zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, mul_zero,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      have hm : max (0 : ℝ) h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
      have hhc : |h| ≤ c := (Real.norm_eq_abs h ▸ hh).le
      exact (sq_le_sq' (by linarith [le_max_left (0 : ℝ) h]) hm).trans
        (by rw [sq]; exact mul_le_mul_of_nonneg_right hhc (abs_nonneg h))
    · rw [max_eq_left hu.le, mul_zero]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hu) fun s hs => by simp [max_eq_left hs.le])
  have hper : Function.Periodic (p3_cosBump t₀ η) (2 * Real.pi) := fun t => by
    simp only [p3_cosBump, show t + 2 * Real.pi - t₀ = t - t₀ + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hc' : Continuous (p3_cosBumpD t₀ η) :=
    ((continuous_const.mul (continuous_const.max
      ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).sub continuous_const))).mul
      (Real.continuous_sin.comp (continuous_id.sub continuous_const))).neg
  have hd : ∀ t : ℝ, HasDerivAt (p3_cosBump t₀ η) (p3_cosBumpD t₀ η t) t := fun t => by
    have h1 := (((hasDerivAt_id t).sub_const t₀).cos).sub_const (Real.cos (η / 2))
    exact ((hpos_sq _).comp t h1).congr_deriv (by simp only [p3_cosBumpD, id_eq]; ring)
  have hcη : 0 ≤ Real.cos (η / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hmx : ∀ t : ℝ, max 0 (Real.cos (t - t₀) - Real.cos (η / 2)) ≤ 1 := fun t =>
    max_le zero_le_one (by linarith [Real.cos_le_one (t - t₀)])
  have hbd : ∀ t : ℝ, 0 ≤ p3_cosBump t₀ η t ∧ p3_cosBump t₀ η t ≤ 1 := fun t =>
    ⟨sq_nonneg _, by
      have hm0 : 0 ≤ max 0 (Real.cos (t - t₀) - Real.cos (η / 2)) := le_max_left _ _
      exact (sq_le_sq' (by linarith) (hmx t)).trans_eq (one_pow 2)⟩
  have hlip : ∀ a b : ℝ, |p3_cosBump t₀ η a - p3_cosBump t₀ η b| ≤ 2 * |a - b| := fun a b => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => by
        rw [p3_cosBumpD, norm_neg, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg zero_le_two (le_max_left _ _))]
        nlinarith [hmx t, Real.abs_sin_le_one (t - t₀), abs_nonneg (Real.sin (t - t₀))])
      (mem_univ b) (mem_univ a)
  have hsupp : ∀ t : ℝ, p3_cosBump t₀ η t ≠ 0 →
      ∃ k : ℤ, t - 2 * Real.pi * (k : ℝ) ∈ Ioo (t₀ - η / 2) (t₀ + η / 2) := fun t hne => by
    have hgt : Real.cos (η / 2) < Real.cos (t - t₀) := by
      by_contra hle
      exact hne (by simp [p3_cosBump, max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))])
    obtain ⟨k, hk⟩ := arcDist_eq_iff t t₀
    have hcs : Real.cos (arcDist t t₀) = Real.cos (t - t₀) := by
      rw [← hk, Real.cos_abs, show t - t₀ - 2 * Real.pi * (k : ℝ) =
        (t - t₀) + (-k : ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi]
    have hlt : arcDist t t₀ < η / 2 := by
      by_contra hge
      linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (arcDist_le_pi t t₀)
        (le_of_not_gt hge)]
    rw [← hk, abs_lt] at hlt
    exact ⟨k, by linarith [hlt.1], by linarith [hlt.2]⟩
  have hint : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), p3_cosBump t₀ η t ^ 2 := by
    let χ2 : ℝ → ℝ := fun t => p3_cosBump t₀ η t ^ 2
    have hχ2c : Continuous χ2 :=
      (Differentiable.continuous fun t => (hd t).differentiableAt).pow 2
    have hsh := (show Function.Periodic χ2 (2 * Real.pi) from fun t => by
      simp only [χ2, hper t]).intervalIntegral_add_eq 0 (t₀ - Real.pi)
    rw [zero_add, show t₀ - Real.pi + 2 * Real.pi = t₀ + Real.pi by ring] at hsh
    rw [hsh, ← intervalIntegral.integral_add_adjacent_intervals
      (hχ2c.intervalIntegrable (t₀ - Real.pi) (t₀ - η / 4))
      (hχ2c.intervalIntegrable (t₀ - η / 4) (t₀ + Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hχ2c.intervalIntegrable (t₀ - η / 4) (t₀ + η / 4))
      (hχ2c.intervalIntegrable (t₀ + η / 4) (t₀ + Real.pi))]
    have h1 : 0 ≤ ∫ t in (t₀ - Real.pi)..(t₀ - η / 4), χ2 t :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have h3 : 0 ≤ ∫ t in (t₀ + η / 4)..(t₀ + Real.pi), χ2 t :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    set gap : ℝ := Real.cos (η / 4) - Real.cos (η / 2)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hgp : 0 < gap := sub_pos.mpr (Real.strictAntiOn_cos
      ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith))
    have h2 := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : t₀ - η / 4 ≤ t₀ + η / 4)
      (intervalIntegrable_const (c := gap ^ 4)) (hχ2c.intervalIntegrable _ _) fun t ht => by
        have hcs : Real.cos (η / 4) ≤ Real.cos (t - t₀) := by
          rw [← Real.cos_abs (t - t₀)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
            (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have hm : gap ≤ max 0 (Real.cos (t - t₀) - Real.cos (η / 2)) :=
          le_trans (by simp only [gap]; linarith) (le_max_right _ _)
        dsimp only [χ2, p3_cosBump]
        rw [show gap ^ 4 = (gap ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg gap) (pow_le_pow_left₀ hgp.le hm 2) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith [mul_pos (show 0 < t₀ + η / 4 - (t₀ - η / 4) by linarith)
      (show 0 < gap ^ 4 by positivity)]
  exact ⟨hper, hc', hd, hbd, hlip, hsupp, hint⟩

private lemma p3_maximizer_local_saturation {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderMaximizer r α f)
    (U : Set (circleOfRadius r)) (hUo : IsOpen U) (hUne : U.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) {κ : ℝ} (hκ : κ < 1) :
    ∃ x ∈ U, ∃ y ∈ U, 0 < circlePathDist r x y ∧ circlePathDist r x y < δ ∧
      κ * circlePathDist r x y ^ α < ‖f x - f y‖ := by
  have hα0 : 0 < α := by linarith [hα.1]
  set κ' : ℝ := max κ (1 / 2)
  have hκ'0 : 0 < κ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hκ'1 : κ' < 1 := max_lt hκ (by norm_num)
  by_contra hno
  have hsub : ∀ x ∈ U, ∀ y ∈ U, circlePathDist r x y < δ →
      ‖f x - f y‖ ≤ κ' * circlePathDist r x y ^ α := fun x hx y hy hd => by
    by_cases h0 : circlePathDist r x y = 0
    · rw [h0, (circlePathDist_eq_zero_iff hr x y).mp h0, sub_self, norm_zero,
        Real.zero_rpow hα0.ne', mul_zero]
    · have hdp : 0 < circlePathDist r x y :=
        lt_of_le_of_ne (circlePathDist_nonneg hr.le x y) (Ne.symm h0)
      by_contra hgt
      exact hno ⟨x, hx, y, hy, hdp, hd, lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (lt_of_not_ge hgt)⟩
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨t₀, rfl⟩ := circleMk_surjective hr x₀
  obtain ⟨η₁, hη₁, hball⟩ :=
    Metric.isOpen_iff.mp (hUo.preimage (circleMk_continuous hr.le)) t₀ hx₀
  set η : ℝ := min η₁ (Real.pi / 4)
  have hη0 : 0 < η := lt_min hη₁ (by positivity)
  have hmU : ∀ t ∈ Ioo (t₀ - η) (t₀ + η), circleMk hr.le t ∈ U := fun t ht =>
    hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, min_le_left η₁ (Real.pi / 4)],
        by linarith [ht.2, min_le_left η₁ (Real.pi / 4)]⟩))
  set h₀ : ℝ := min (δ / (2 * r)) (η / 2)
  have hh₀ : 0 < h₀ := lt_min (by positivity) (half_pos hη0)
  have hrh₀ : 0 < (r * h₀) ^ α := by positivity
  obtain ⟨hχp, hχ'c, hχd, hχb, hχl, hχs, hIχ⟩ := p3_perBump_props hη0 (min_le_right _ _) t₀
  let χ : ℝ → ℝ := p3_cosBump t₀ η
  let χ' : ℝ → ℝ := p3_cosBumpD t₀ η
  set Iχ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), χ t ^ 2
  have hAf : 0 ≤ enclosedArea r f :=
    (const_loop_areas hr 0 fun _ => rfl).1 ▸ hf.2 _ (p3_const_zero_holder hr)
  let F : ℝ → ℂ := fun t => toComplexVec (f (circleMk hr.le t))
  have hFp : Function.Periodic F (2 * Real.pi) := fun t => by
    simp only [F, p3_circleMk_periodic hr.le t]
  have hFsh : ∀ t h : ℝ, h ∈ Ioc 0 Real.pi → ‖F (t + h) - F t‖ ≤ (r * h) ^ α := fun t h hh => by
    simpa only [F, ← toComplexVec_sub, toComplexVec_norm] using
      (isHolderCurve_iff_shift hr hα0 f).mp hf.1 t h hh
  set c₀ : ℝ := (1 - κ') / 2 * r ^ α
  have hc₀ : 0 < c₀ := mul_pos (half_pos (sub_pos.mpr hκ'1)) (by positivity)
  have hstep : ∀ n : ℕ, 2 ≤ n →
      2 * (c₀ * (n : ℝ) ^ (-α)) < (r * h₀) ^ α →
      (1 / 2 : ℝ) * Iχ * c₀ * (n : ℝ) ^ (1 - α) ≤ 4 * enclosedArea r f / (r * h₀) ^ α := by
    intro n hn hns
    have hnl : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set εn : ℝ := c₀ * (n : ℝ) ^ (-α)
    have hεn : 0 < εn := by positivity
    set σn : ℝ := 1 - 2 * εn / (r * h₀) ^ α
    have hσ0 : 0 < σn := sub_pos.mpr ((div_lt_one hrh₀).mpr hns)
    have hσ1 : σn < 1 := sub_lt_self 1 (by positivity)
    let W : ℝ → ℂ := fun t => (εn : ℂ) * (χ t : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))
    let W' : ℝ → ℂ := fun t =>
      (εn : ℂ) * ((χ' t : ℂ) + (χ t : ℂ) * (Complex.I * (n : ℂ))) *
        Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))
    have hWp : Function.Periodic W (2 * Real.pi) := fun t => by
      have hp1 : χ (t + 2 * Real.pi) = χ t := hχp t
      have hp2 := p3_exp_int_periodic (n : ℤ) t
      have hp2' : Complex.exp (Complex.I * (n : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by exact_mod_cast hp2
      dsimp only [W]; rw [hp1, hp2']
    have hχc : Continuous χ := Differentiable.continuous fun t => (hχd t).differentiableAt
    have hW'c : Continuous W' :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp hχ'c).add
        ((Complex.continuous_ofReal.comp hχc).mul continuous_const))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hWd : ∀ t : ℝ, HasDerivAt W (W' t) t := fun t => by
      have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)))
          (Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) t := by
        simpa [mul_comm (Complex.I * (n : ℂ))] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (n : ℂ))).cexp
      have hpr : HasDerivAt (fun s : ℝ => (χ s : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)))
          ((χ' t : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) +
            (χ t : ℂ) * (Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))) t :=
        (hχd t).ofReal_comp.mul he
      simpa only [W, W', mul_assoc, mul_add, add_mul] using hpr.const_mul (εn : ℂ)
    have hexp1 : ∀ s : ℝ, ‖Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))‖ = 1 := fun s => by
      rw [show Complex.I * (n : ℂ) * (s : ℂ) = (((n : ℝ) * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hW2 : ∀ t h : ℝ, ‖W (t + h) - W t‖ ≤ 2 * εn := fun t h => by
      have hb : ∀ s : ℝ, ‖W s‖ ≤ εn := fun s => by
        rw [norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hεn.le, Real.norm_of_nonneg (hχb s).1]
        exact mul_le_of_le_one_right hεn.le (hχb s).2
      linarith [norm_sub_le (W (t + h)) (W t), hb (t + h), hb t]
    have hWhol : ∀ t h : ℝ, 0 < h → ‖W (t + h) - W t‖ ≤ (1 - κ') * (r * h) ^ α := fun t h hh => by
      have hlip : ‖W (t + h) - W t‖ ≤ 2 * εn * ((n : ℝ) * h) := by
        have hsp : W (t + h) - W t =
            (εn : ℂ) * ((χ (t + h) - χ t : ℝ) : ℂ) *
              Complex.exp (Complex.I * (n : ℂ) * ((t + h : ℝ) : ℂ)) +
            (εn : ℂ) * (χ t : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) *
              (Complex.exp (Complex.I * (((n : ℝ) * h : ℝ) : ℂ)) - 1) := by
          simp only [W, show Complex.I * (n : ℂ) * ((t + h : ℝ) : ℂ) =
            Complex.I * (n : ℂ) * (t : ℂ) + Complex.I * (((n : ℝ) * h : ℝ) : ℂ) by
              push_cast; ring, Complex.exp_add]; push_cast; ring
        rw [hsp]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hexp1, mul_one, norm_mul, norm_mul, norm_mul, hexp1, mul_one,
          p3_norm_exp_sub_one, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hεn.le, Real.norm_of_nonneg (hχb t).1, Real.norm_eq_abs]
        have h1 : |χ (t + h) - χ t| ≤ (n : ℝ) * h := by
          simpa [abs_of_pos hh] using (hχl (t + h) t).trans
            (mul_le_mul_of_nonneg_right hnl (abs_nonneg _))
        have hsn : 2 * |Real.sin ((n : ℝ) * h / 2)| ≤ (n : ℝ) * h := by
          have hnh2 : 0 < (n : ℝ) * h / 2 := by positivity
          have hs0 : |Real.sin ((n : ℝ) * h / 2)| ≤ |(n : ℝ) * h / 2| := Real.abs_sin_le_abs
          rw [abs_of_pos hnh2] at hs0; linarith
        have h2 : χ t * (2 * |Real.sin ((n : ℝ) * h / 2)|) ≤ (n : ℝ) * h :=
          (mul_le_of_le_one_left (by positivity) (hχb t).2).trans hsn
        change εn * |χ (t + h) - χ t| + εn * χ t * (2 * |Real.sin ((n : ℝ) * h / 2)|) ≤ _
        nlinarith
      have hintp : ‖W (t + h) - W t‖ ≤ 2 * εn * ((n : ℝ) * h) ^ α := by
        by_cases h1 : 1 ≤ (n : ℝ) * h
        · exact (hW2 t h).trans
            (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 hα0.le))
        · have hnh : 0 < (n : ℝ) * h := mul_pos hnp hh
          have hrp : (n : ℝ) * h ≤ ((n : ℝ) * h) ^ α := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hnh (le_of_not_ge h1) hα.2.le
          exact hlip.trans (mul_le_mul_of_nonneg_left hrp (mul_nonneg zero_le_two hεn.le))
      refine hintp.trans_eq ?_
      simp only [εn, c₀, Real.mul_rpow hnp.le hh.le, Real.mul_rpow hr.le hh.le]
      rw [show 2 * ((1 - κ') / 2 * r ^ α * (n : ℝ) ^ (-α)) * ((n : ℝ) ^ α * h ^ α) =
        (1 - κ') * (r ^ α * h ^ α) * ((n : ℝ) ^ (-α) * (n : ℝ) ^ α) by ring,
        ← Real.rpow_add hnp, neg_add_cancel, Real.rpow_zero, mul_one]
    have hadm : ∀ sgn : ℂ, ‖sgn‖ = 1 → IsHolderCurve r α
        (complexLoopToCircle r fun t => (σn : ℂ) * F t + sgn * W t) := fun sgn hsgn => by
      have hp : Function.Periodic (fun t => (σn : ℂ) * F t + sgn * W t) (2 * Real.pi) :=
        fun t => by simp only [hFp t, hWp t]
      rw [isHolderCurve_iff_shift hr hα0]
      intro t h hh
      have hh0' : 0 < h := hh.1
      rw [← toComplexVec_norm, toComplexVec_sub, complexLoopToCircle_circleMk hr hp (t + h),
        complexLoopToCircle_circleMk hr hp t,
        show (σn : ℂ) * F (t + h) + sgn * W (t + h) - ((σn : ℂ) * F t + sgn * W t) =
          (σn : ℂ) * (F (t + h) - F t) + sgn * (W (t + h) - W t) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hsgn, one_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      by_cases hge : h₀ ≤ h
      · have h2 : ‖W (t + h) - W t‖ ≤ (1 - σn) * (r * h) ^ α := (hW2 t h).trans (by
          rw [show 2 * εn = (1 - σn) * (r * h₀) ^ α by
            simp only [σn]; field_simp [hrh₀.ne']; ring]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by gcongr) hα0.le) (by linarith))
        linarith [mul_le_mul_of_nonneg_left (hFsh t h hh) hσ0.le]
      · have hlt : h < h₀ := lt_of_not_ge hge
        have hhe : h < η / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
        by_cases hz : χ (t + h) = 0 ∧ χ t = 0
        · simp only [W, hz.1, hz.2, Complex.ofReal_zero, mul_zero, zero_mul, sub_self,
            norm_zero, add_zero]
          exact (mul_le_mul_of_nonneg_left (hFsh t h hh) hσ0.le).trans
            (mul_le_of_le_one_left (by positivity) hσ1.le)
        · have hex : ∃ k : ℤ, t - 2 * Real.pi * (k : ℝ) ∈ Ioo (t₀ - η) (t₀ + η) ∧
              t - 2 * Real.pi * (k : ℝ) + h ∈ Ioo (t₀ - η) (t₀ + η) := by
            by_cases h1 : χ t ≠ 0
            · obtain ⟨k, hk⟩ := hχs t h1
              exact ⟨k, ⟨by linarith [hk.1], by linarith [hk.2]⟩,
                ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
            · obtain ⟨k, hk⟩ := hχs (t + h) fun hc => hz ⟨hc, not_not.mp h1⟩
              exact ⟨k, ⟨by linarith [hk.1], by linarith [hk.2]⟩,
                ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
          obtain ⟨k, hs1, hs2⟩ := hex
          set s : ℝ := t - 2 * Real.pi * (k : ℝ)
          have hFs : F (t + h) - F t = F (s + h) - F s := by
            have p1 : F s = F t := by
              simpa [s, sub_eq_add_neg, mul_comm (2 * Real.pi)] using hFp.int_mul (-k) t
            have p2 : F (s + h) = F (t + h) := by
              rw [show s + h = t + h - 2 * Real.pi * (k : ℝ) by simp only [s]; ring]
              simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using hFp.int_mul (-k) (t + h)
            rw [p1, p2]
          have hd_le : circlePathDist r (circleMk hr.le (s + h)) (circleMk hr.le s) ≤ r * h := by
            rw [circlePathDist_circleMk hr]
            exact mul_le_mul_of_nonneg_left
              ((arcDist_le_abs _ _).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hh0'])) hr.le
          have hd_lt : circlePathDist r (circleMk hr.le (s + h)) (circleMk hr.le s) < δ := by
            have h1 := (lt_div_iff₀ (show 0 < 2 * r by positivity)).mp
              (lt_of_lt_of_le hlt (min_le_left _ _))
            nlinarith
          have hFloc : ‖F (t + h) - F t‖ ≤ κ' * (r * h) ^ α := by
            rw [hFs]; simp only [F, ← toComplexVec_sub, toComplexVec_norm]
            exact (hsub _ (hmU _ hs2) _ (hmU _ hs1) hd_lt).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (circlePathDist_nonneg hr.le _ _) hd_le hα0.le) hκ'0.le)
          have hσF : σn * ‖F (t + h) - F t‖ ≤ κ' * (r * h) ^ α :=
            (mul_le_mul_of_nonneg_left hFloc hσ0.le).trans
              (mul_le_of_le_one_left (by positivity) hσ1.le)
          linarith [hWhol t h hh0']
    obtain ⟨g, hgh, hga⟩ := holder_enclosedArea_perturb_sign hr hα.1 hα.2 hf.1 σn hWp hW'c hWd
      (by simpa using hadm 1 norm_one) (by simpa [sub_eq_add_neg] using hadm (-1) (by simp))
    have hWim : ∀ t : ℝ, (starRingEnd ℂ (W t) * W' t).im = (n : ℝ) * εn ^ 2 * χ t ^ 2 := fun t => by
      have hn1 : starRingEnd ℂ (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hexp1, one_pow,
          Complex.ofReal_one]
      have ha : starRingEnd ℂ (W t) * W' t = (((εn ^ 2 * χ t * χ' t : ℝ) : ℂ) +
          (((n : ℝ) * εn ^ 2 * χ t ^ 2 : ℝ) : ℂ) * Complex.I) *
          (starRingEnd ℂ (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) := by
        simp only [W, W', map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [ha, hn1, mul_one, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im,
        Complex.ofReal_re]
    simp_rw [hWim, intervalIntegral.integral_const_mul] at hga
    have h1σ : 1 - σn ^ 2 ≤ 4 * εn / (r * h₀) ^ α := by
      calc 1 - σn ^ 2 = (1 - σn) * (1 + σn) := by ring
        _ ≤ (1 - σn) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 4 * εn / (r * h₀) ^ α := by simp only [σn]; ring
    have hgain : ((1 / 2 : ℝ) * Iχ * (n : ℝ) * εn) * εn ≤
        (4 * enclosedArea r f / (r * h₀) ^ α) * εn := by
      calc ((1 / 2 : ℝ) * Iχ * (n : ℝ) * εn) * εn
          = (1 / 2 : ℝ) * ((n : ℝ) * εn ^ 2 * Iχ) := by ring
        _ ≤ (1 - σn ^ 2) * enclosedArea r f := by linarith [hf.2 g hgh]
        _ ≤ (4 * εn / (r * h₀) ^ α) * enclosedArea r f := mul_le_mul_of_nonneg_right h1σ hAf
        _ = (4 * enclosedArea r f / (r * h₀) ^ α) * εn := by ring
    refine (le_of_eq ?_).trans (le_of_mul_le_mul_right hgain hεn)
    rw [show (1 - α : ℝ) = 1 + -α by ring, Real.rpow_add hnp, Real.rpow_one]
    simp only [εn]; ring
  have hev3 : ∀ᶠ n : ℕ in atTop, 2 * (c₀ * (n : ℝ) ^ (-α)) < (r * h₀) ^ α := by
    have ht : Tendsto (fun n : ℕ => 2 * (c₀ * (n : ℝ) ^ (-α))) atTop (nhds 0) := by
      simpa using (((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).const_mul
        c₀).const_mul 2
    exact ht.eventually (Iio_mem_nhds hrh₀)
  have hev4 : ∀ᶠ n : ℕ in atTop,
      4 * enclosedArea r f / (r * h₀) ^ α < (1 / 2 : ℝ) * Iχ * c₀ * (n : ℝ) ^ (1 - α) :=
    (Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (sub_pos.mpr hα.2)).comp
        tendsto_natCast_atTop_atTop)).eventually_gt_atTop _
  obtain ⟨n, ⟨hn1, hn3⟩, hn4⟩ := (((eventually_ge_atTop 2).and hev3).and hev4).exists
  exact not_le_of_gt hn4 (hstep n hn1 hn3)

private lemma p3_maximizer_not_higher_holder {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderMaximizer r α f)
    (U : Set (circleOfRadius r)) (hUo : IsOpen U) (hUne : U.Nonempty) {β : ℝ} (hβ : α < β) :
    ¬ ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ C * circlePathDist r x y ^ β := by
  rintro ⟨C, hC⟩
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ : ℝ := (2 * C') ^ (-(1 / (β - α)))
  obtain ⟨x, hx, y, hy, hd0, hdδ, hsat⟩ := p3_maximizer_local_saturation hr hα hf U hUo hUne
    (by positivity : 0 < δ) (by norm_num : (1 / 2 : ℝ) < 1)
  have hle : ‖f x - f y‖ ≤ (1 / 2 : ℝ) * circlePathDist r x y ^ α := by
    calc ‖f x - f y‖ ≤ C' * circlePathDist r x y ^ β := (hC x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ = C' * circlePathDist r x y ^ (β - α) * circlePathDist r x y ^ α := by
          rw [mul_assoc, ← Real.rpow_add hd0, sub_add_cancel]
      _ ≤ C' * δ ^ (β - α) * circlePathDist r x y ^ α := by gcongr
      _ = (1 / 2 : ℝ) * circlePathDist r x y ^ α := by
          congr 1; simp only [δ, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * C')]
          have hba : β - α ≠ 0 := (sub_pos.mpr hβ).ne'
          rw [show -(1 / (β - α)) * (β - α) = -1 by field_simp [hba], Real.rpow_neg_one]
          field_simp [hC'.ne']
  linarith

private lemma p3_maximizer_not_lipschitz {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderMaximizer r α f)
    (U : Set (circleOfRadius r)) (hUo : IsOpen U) (hUne : U.Nonempty) :
    ¬ ∃ L : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ L * circlePathDist r x y := fun ⟨L, hL⟩ =>
  p3_maximizer_not_higher_holder hr hα hf U hUo hUne hα.2
    ⟨L, fun x hx y hy => by simpa using hL x hx y hy⟩

private lemma p3_maximizer_not_c1 {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderMaximizer r α f)
    {a b : ℝ} (hab : a < b) :
    ¬ ∃ g : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 g (Ioo a b) ∧
      ∀ t ∈ Ioo a b, ∀ x : circleOfRadius r,
        x.1 = planeVec (r * Real.cos t) (r * Real.sin t) → f x = g t := by
  rintro ⟨g, hg, hfg⟩
  set m : ℝ := (a + b) / 2
  set η : ℝ := min ((b - a) / 4) (Real.pi / 4)
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hη_ba : η ≤ (b - a) / 4 := min_le_left _ _
  have hη_pi : η ≤ Real.pi / 4 := min_le_right _ _
  have hsub : Icc (m - η) (m + η) ⊆ Ioo a b := fun t ht =>
    ⟨by simp only [m] at ht; linarith [ht.1], by simp only [m] at ht; linarith [ht.2]⟩
  have hgd : ∀ t ∈ Icc (m - η) (m + η), DifferentiableAt ℝ g t := fun t ht =>
    (hg.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hsub ht))
  have hfc : ContinuousOn (fun t : ℝ => ‖fderiv ℝ g t‖) (Icc (m - η) (m + η)) :=
    (continuous_norm.comp_continuousOn
      ((hg.continuousOn_fderivWithin isOpen_Ioo.uniqueDiffOn le_rfl).mono hsub)).congr fun t ht =>
      by simp [fderivWithin_of_isOpen isOpen_Ioo (hsub ht)]
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  have hglip : ∀ s ∈ Ioo (m - η) (m + η), ∀ t ∈ Ioo (m - η) (m + η),
      ‖g s - g t‖ ≤ max L 0 * |s - t| := fun s hs t ht => by
    simpa [Real.norm_eq_abs] using
      (convex_Icc (m - η) (m + η)).norm_image_sub_le_of_norm_fderivWithin_le
        (fun u hu => (hgd u hu).differentiableWithinAt) (fun u hu => by
          rw [(hgd u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc (by linarith) u hu)]
          exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hL u hu).trans (le_max_left _ _)))
        ⟨ht.1.le, ht.2.le⟩ ⟨hs.1.le, hs.2.le⟩
  let x₀ : circleOfRadius r := circleMk hr.le m
  let U : Set (circleOfRadius r) := {x | circlePathDist r x x₀ < r * η}
  have hct_d : Continuous fun x : circleOfRadius r => circlePathDist r x x₀ := by
    have h0 : Continuous fun x : circleOfRadius r =>
        r * Real.arccos (@inner ℝ _ _ x.1 x₀.1 / (r * r)) :=
      continuous_const.mul (Real.continuous_arccos.comp
        ((continuous_subtype_val.inner continuous_const).div_const (r * r)))
    exact h0.congr fun x => by
      simp only [circlePathDist, InnerProductGeometry.angle]
      rw [show ‖x.1‖ = r from x.2, show ‖x₀.1‖ = r from x₀.2]
  have hUo : IsOpen U := isOpen_lt hct_d continuous_const
  have hUne : U.Nonempty := ⟨x₀, by
    change circlePathDist r x₀ x₀ < r * η; rw [circlePathDist_self]; positivity⟩
  have hpar : ∀ x ∈ U, ∃ t ∈ Ioo (m - η) (m + η), x = circleMk hr.le t := fun x hx => by
    obtain ⟨s, rfl⟩ := circleMk_surjective hr x
    have harc : arcDist s m < η :=
      lt_of_mul_lt_mul_left (by rwa [← circlePathDist_circleMk hr]) hr.le
    obtain ⟨k, hk⟩ := arcDist_eq_iff s m
    have hlt : |s - 2 * Real.pi * (k : ℝ) - m| < η := by
      rwa [show s - 2 * Real.pi * (k : ℝ) - m = s - m - 2 * Real.pi * (k : ℝ) by ring, hk]
    rw [abs_lt] at hlt
    refine ⟨s - 2 * Real.pi * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    symm; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
      (p3_circleMk_periodic hr.le).int_mul (-k) s
  refine p3_maximizer_not_lipschitz hr hα hf U hUo hUne ⟨max L 0 / r, fun x hx y hy => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hpar x hx
  obtain ⟨t, ht, rfl⟩ := hpar y hy
  have harc : arcDist s t = |s - t| := by
    rcases le_total t s with hst | hst
    · have hh : s - t ∈ Icc (0 : ℝ) Real.pi := ⟨sub_nonneg.mpr hst, by linarith [hs.2, ht.1]⟩
      simpa [abs_of_nonneg hh.1] using arcDist_add_of_mem hh t
    · have hh : t - s ∈ Icc (0 : ℝ) Real.pi := ⟨sub_nonneg.mpr hst, by linarith [ht.2, hs.1]⟩
      rw [arcDist_symm, abs_sub_comm]; simpa [abs_of_nonneg hh.1] using arcDist_add_of_mem hh s
  rw [hfg s (hsub ⟨hs.1.le, hs.2.le⟩) _ rfl, hfg t (hsub ⟨ht.1.le, ht.2.le⟩) _ rfl,
    circlePathDist_circleMk hr, harc, show max L 0 / r * (r * |s - t|) = max L 0 * |s - t| by
      field_simp [hr.ne']]
  exact hglip s hs t ht

/-- Fractal roughness of every global maximizer of the planar Hölder isoperimetric problem for
`r > 0` and `α ∈ (1/2, 1)`:
1. on every nonempty open subset `U ⊆ S_r`, `f` attains unit infinitesimal `α`-Hölder constant;
2. `f` is not locally `β`-Hölder on any nonempty open `U ⊆ S_r` for any `β > α`;
3. `f` is not locally Lipschitz on any nonempty open `U ⊆ S_r`;
4. `f` admits no `C¹` angular representation on any nonempty open interval `(a, b) ⊆ ℝ`. -/
theorem holder_maximizer_nowhere_smooth {r α : ℝ} (hr : 0 < r)
    (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderMaximizer r α f) :
    (∀ (U : Set (circleOfRadius r)), IsOpen U → U.Nonempty →
      ∀ δ : ℝ, 0 < δ → ∀ κ : ℝ, κ < 1 →
        ∃ x ∈ U, ∃ y ∈ U,
          0 < circlePathDist r x y ∧ circlePathDist r x y < δ ∧
            κ * circlePathDist r x y ^ α < ‖f x - f y‖) ∧
    (∀ (U : Set (circleOfRadius r)), IsOpen U → U.Nonempty →
      ∀ β : ℝ, α < β →
        ¬ ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ C * circlePathDist r x y ^ β) ∧
    (∀ (U : Set (circleOfRadius r)), IsOpen U → U.Nonempty →
      ¬ ∃ L : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ L * circlePathDist r x y) ∧
    (∀ a b : ℝ, a < b →
      ¬ ∃ g : ℝ → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ 1 g (Set.Ioo a b) ∧
          ∀ t ∈ Set.Ioo a b, ∀ x : circleOfRadius r,
            x.1 = planeVec (r * Real.cos t) (r * Real.sin t) → f x = g t) :=
  ⟨fun U hUo hUne _ hδ _ hκ => p3_maximizer_local_saturation hr hα hf U hUo hUne hδ hκ,
    fun U hUo hUne _ hβ => p3_maximizer_not_higher_holder hr hα hf U hUo hUne hβ,
    fun U hUo hUne => p3_maximizer_not_lipschitz hr hα hf U hUo hUne,
    fun _ _ hab => p3_maximizer_not_c1 hr hα hf hab⟩

private noncomputable def p3_steiner (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ({y : ℝ | (p.1, y) ∈ S}).Nonempty ∧
    |p.2| ≤ (sSup {y : ℝ | (p.1, y) ∈ S} - sInf {y : ℝ | (p.1, y) ∈ S}) / 2}

private lemma p3_steiner_step {D : ℝ} {S : Set (ℝ × ℝ)} (hSc : IsCompact S)
    (hd : ∀ p ∈ S, ∀ q ∈ S, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2) :
    IsCompact (p3_steiner S) ∧ volume S ≤ volume (p3_steiner S) ∧
      (∀ p ∈ p3_steiner S, ∀ q ∈ p3_steiner S, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2) ∧
      (∀ p ∈ p3_steiner S, (p.1, -p.2) ∈ p3_steiner S) ∧
      ((∀ p ∈ S, (-p.1, p.2) ∈ S) → ∀ p ∈ p3_steiner S, (-p.1, p.2) ∈ p3_steiner S) := by
  let sl : ℝ → Set ℝ := fun x => {y : ℝ | (x, y) ∈ S}
  obtain ⟨R, hR⟩ := hSc.isBounded.subset_closedBall (0, 0)
  have hsl : ∀ x : ℝ, IsCompact (sl x) := fun x =>
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ) R)
      (hSc.isClosed.preimage (continuous_const.prodMk continuous_id)) fun y hy =>
      Metric.mem_closedBall.mpr ((le_max_right _ _).trans
        (Prod.dist_eq.symm.trans_le (Metric.mem_closedBall.mp (hR hy))))
  have hcomp : IsCompact (p3_steiner S) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0, 0) (max R 0)) ?_ ?_
    · refine IsSeqClosed.isClosed fun u p hu hut => ?_
      obtain ⟨qa, hqa, φ₁, hφ₁, ht₁⟩ :=
        hSc.isSeqCompact fun n => (hsl (u n).1).sInf_mem (hu n).1
      obtain ⟨qb, hqb, φ₂, hφ₂, ht₂⟩ :=
        hSc.isSeqCompact fun k => (hsl (u (φ₁ k)).1).sSup_mem (hu (φ₁ k)).1
      have hux : Tendsto (fun k => (u (φ₁ (φ₂ k))).1) atTop (nhds p.1) :=
        (continuous_fst.tendsto p).comp (hut.comp (hφ₁.comp hφ₂).tendsto_atTop)
      have hqax : qa.1 = p.1 := tendsto_nhds_unique
        ((continuous_fst.tendsto qa).comp (ht₁.comp hφ₂.tendsto_atTop)) hux
      have hqbx : qb.1 = p.1 := tendsto_nhds_unique ((continuous_fst.tendsto qb).comp ht₂) hux
      have ham : qa.2 ∈ sl p.1 := show (p.1, qa.2) ∈ S from hqax ▸ hqa
      have hbm : qb.2 ∈ sl p.1 := show (p.1, qb.2) ∈ S from hqbx ▸ hqb
      have hyle : |p.2| ≤ (qb.2 - qa.2) / 2 := le_of_tendsto_of_tendsto
        (((continuous_abs.comp continuous_snd).tendsto p).comp
          (hut.comp (hφ₁.comp hφ₂).tendsto_atTop))
        ((((continuous_snd.tendsto qb).comp ht₂).sub
          ((continuous_snd.tendsto qa).comp (ht₁.comp hφ₂.tendsto_atTop))).div_const 2)
        (Eventually.of_forall fun k => (hu (φ₁ (φ₂ k))).2)
      exact ⟨⟨qa.2, ham⟩, hyle.trans (by
        linarith [csInf_le (hsl p.1).bddBelow ham, le_csSup (hsl p.1).bddAbove hbm])⟩
    · rintro ⟨x, y⟩ ⟨hne, hy⟩
      have hpa := Prod.dist_eq.symm.trans_le
        (Metric.mem_closedBall.mp (hR ((hsl x).sInf_mem hne)))
      have hpb := Prod.dist_eq.symm.trans_le
        (Metric.mem_closedBall.mp (hR ((hsl x).sSup_mem hne)))
      have hxR : |x| ≤ R := by simpa using (le_max_left _ _).trans hpa
      have haR : |sInf (sl x)| ≤ R := by simpa using (le_max_right _ _).trans hpa
      have hbR : |sSup (sl x)| ≤ R := by simpa using (le_max_right _ _).trans hpb
      rw [abs_le] at haR hbR
      rw [Metric.mem_closedBall, Prod.dist_eq]; simp only [Real.dist_eq, sub_zero]
      exact max_le (hxR.trans (le_max_left _ _)) ((by linarith : |y| ≤ R).trans (le_max_left _ _))
  have hvol : volume S ≤ volume (p3_steiner S) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply hSc.isClosed.measurableSet,
      Measure.prod_apply hcomp.isClosed.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hne : (sl x).Nonempty
    · set a := sInf (sl x); set b := sSup (sl x)
      have hfib : Prod.mk x ⁻¹' p3_steiner S = Icc (-(b - a) / 2) ((b - a) / 2) := by
        ext y; change (sl x).Nonempty ∧ |y| ≤ (b - a) / 2 ↔ _
        rw [and_iff_right hne, abs_le, neg_div]; rfl
      calc volume (Prod.mk x ⁻¹' S) ≤ volume (Icc a b) := measure_mono fun y hy =>
            ⟨csInf_le (hsl x).bddBelow hy, le_csSup (hsl x).bddAbove hy⟩
        _ = volume (Prod.mk x ⁻¹' p3_steiner S) := by
            rw [hfib, Real.volume_Icc, Real.volume_Icc]; congr 1; ring
    · change volume (sl x) ≤ _; simp [not_nonempty_iff_eq_empty.mp hne]
  have hdm : ∀ p ∈ p3_steiner S, ∀ q ∈ p3_steiner S,
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2 := fun p hp q hq => by
    have ha₁ := (hsl p.1).sInf_mem hp.1; have hb₁ := (hsl p.1).sSup_mem hp.1
    have ha₂ := (hsl q.1).sInf_mem hq.1; have hb₂ := (hsl q.1).sSup_mem hq.1
    have hdf : |p.2 - q.2| ≤ (|sSup (sl p.1) - sInf (sl q.1)| +
        |sSup (sl q.1) - sInf (sl p.1)|) / 2 := by
      linarith [hp.2, hq.2, abs_sub p.2 q.2, le_abs_self (sSup (sl p.1) - sInf (sl q.1)),
        le_abs_self (sSup (sl q.1) - sInf (sl p.1))]
    rcases le_total |sSup (sl q.1) - sInf (sl p.1)| |sSup (sl p.1) - sInf (sl q.1)| with hc | hc
    · have hsq : (p.2 - q.2) ^ 2 ≤ (sSup (sl p.1) - sInf (sl q.1)) ^ 2 := by
        rw [← sq_abs, ← sq_abs (sSup (sl p.1) - sInf (sl q.1))]
        exact sq_le_sq' (by linarith [abs_nonneg (p.2 - q.2)]) (by linarith)
      linarith [hd _ hb₁ _ ha₂]
    · have hsq : (p.2 - q.2) ^ 2 ≤ (sSup (sl q.1) - sInf (sl p.1)) ^ 2 := by
        rw [← sq_abs, ← sq_abs (sSup (sl q.1) - sInf (sl p.1))]
        exact sq_le_sq' (by linarith [abs_nonneg (p.2 - q.2)]) (by linarith)
      linarith [hd _ ha₁ _ hb₂]
  refine ⟨hcomp, hvol, hdm, fun p ⟨h1, h2⟩ => ⟨h1, by simpa [abs_neg] using h2⟩,
    fun hS p ⟨h1, h2⟩ => ?_⟩
  have heq : {y : ℝ | (-p.1, y) ∈ S} = {y : ℝ | (p.1, y) ∈ S} := Set.ext fun y =>
    ⟨fun h => show (p.1, y) ∈ S by simpa using hS (-p.1, y) h, fun h => hS (p.1, y) h⟩
  exact ⟨by dsimp only; rwa [heq], by dsimp only; rwa [heq]⟩

/-- Bieberbach's planar isodiametric inequality: every subset `E ⊆ ℝ²` of Euclidean diameter at
most `D ≥ 0` has two-dimensional Lebesgue measure at most `(π / 4) * D²`. -/
theorem planar_isodiametric_bieberbach {D : ℝ} (hD : 0 ≤ D)
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ D) :
    MeasureTheory.volume E ≤ ENNReal.ofReal (Real.pi / 4 * D ^ 2) := by
  by_cases hne : E.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    set K := closure E
    have hKc : IsCompact K := IsCompact.of_isClosed_subset (isCompact_closedBall p₀ D)
      isClosed_closure (closure_minimal
        (fun x hx => Metric.mem_closedBall.mpr (dist_eq_norm x p₀ ▸ hdiam x hx p₀ hp₀))
        Metric.isClosed_closedBall)
    have hKd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D := fun x hx y hy => by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hKc.isBounded hx hy).trans
        ((Metric.diam_closure (s := E)).trans_le
        (Metric.diam_le_of_forall_dist_le hD fun u hu v hv => dist_eq_norm u v ▸ hdiam u hu v hv))
    let e : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v => (v.ofLp 0, v.ofLp 1)
    have hl : ∀ v : EuclideanSpace ℝ (Fin 2), planeVec (e v).1 (e v).2 = v := fun v => by
      ext i; fin_cases i <;> simp [e, planeVec]
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    set S₀ : Set (ℝ × ℝ) := e '' K
    have hS₀c : IsCompact S₀ :=
      hKc.image ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))
    have hS₀_pre : e ⁻¹' S₀ = K := Set.ext fun v =>
      ⟨fun ⟨w, hw, hwv⟩ => by rwa [← hl v, ← hwv, hl w], fun hv => ⟨v, hv, rfl⟩⟩
    have hS₀d : ∀ p ∈ S₀, ∀ q ∈ S₀, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2 := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← planeVec_norm_sq, ← planeVec_sub, hl, hl]
      exact sq_le_sq' (by linarith [norm_nonneg (x - y)]) (hKd x hx y hy)
    obtain ⟨hS₁c, hS₁v, hS₁d, hS₁s, _⟩ := p3_steiner_step hS₀c hS₀d
    set S₁' : Set (ℝ × ℝ) := Prod.swap '' p3_steiner S₀
    have hS₁'c : IsCompact S₁' := hS₁c.image continuous_swap
    have hS₁'v : volume (p3_steiner S₀) = volume S₁' := by
      have hp : Prod.swap ⁻¹' S₁' = p3_steiner S₀ := Set.ext fun p => by simp [S₁', Prod.swap_inj]
      have hsw := (Measure.measurePreserving_swap
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage
        hS₁'c.isClosed.measurableSet.nullMeasurableSet
      change volume (Prod.swap ⁻¹' S₁') = volume S₁' at hsw; rwa [hp] at hsw
    obtain ⟨hS₂c, hS₂v, hS₂d, hS₂s2, hS₂s1⟩ := p3_steiner_step hS₁'c
      (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; simpa [add_comm] using hS₁d p hp q hq)
    have hS₁'s : ∀ p ∈ S₁', (-p.1, p.2) ∈ S₁' := by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨(p.1, -p.2), hS₁s p hp, rfl⟩
    have hsub : e ⁻¹' p3_steiner S₁' ⊆ Metric.closedBall 0 (D / 2) := fun v hv => by
      have hbd := hS₂d (e v) hv (-(e v).1, -(e v).2) (hS₂s2 _ (hS₂s1 hS₁'s (e v) hv))
      have hsq : ‖v‖ ^ 2 ≤ (D / 2) ^ 2 := by rw [← hl v, planeVec_norm_sq]; linarith
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_sq_le_sq hsq (by positivity)
    have hball : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (D / 2)) =
        ENNReal.ofReal (Real.pi / 4 * D ^ 2) := by
      rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    calc volume E ≤ volume K := measure_mono subset_closure
      _ = volume S₀ := by
          rw [← hS₀_pre, hmp.measure_preimage hS₀c.isClosed.measurableSet.nullMeasurableSet]
      _ ≤ volume (p3_steiner S₁') := (hS₁v.trans_eq hS₁'v).trans hS₂v
      _ = volume (e ⁻¹' p3_steiner S₁') :=
          (hmp.measure_preimage hS₂c.isClosed.measurableSet.nullMeasurableSet).symm
      _ ≤ ENNReal.ofReal (Real.pi / 4 * D ^ 2) := hball ▸ measure_mono hsub
  · simp [not_nonempty_iff_eq_empty.mp hne]

private lemma p3_integral_le_of_winding_bound {r α : ℝ} (hr : 0 < r) (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    (M : ℕ) {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)} (hf : IsHolderCurve r α f)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : Integrable w volume)
    (hsupp : ∀ z, windingNumber r f z = 0 → w z ≤ 0) (hae : ∀ᵐ z, w z ≤ (M : ℝ)) :
    ∫ z, w z ≤ (M : ℝ) * (Real.pi / 4) * (Real.pi * r) ^ (2 * α) := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < w z}
  have hSv : volume S ≤ ENNReal.ofReal ((Real.pi / 4) * (Real.pi * r) ^ (2 * α)) := by
    refine (measure_mono (s := S) (t := {z | windingNumber r f z ≠ 0})
      fun z hz h0 => not_le_of_gt hz (hsupp z h0)).trans ?_
    refine (planar_isodiametric_bieberbach (by positivity) _ fun _ h₁ _ h₂ =>
      holder_winding_support_diam hr (by linarith [hα.1]) hf h₁ h₂).trans_eq ?_
    congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), mul_comm α]; norm_cast
  have hSnm : NullMeasurableSet S volume :=
    hw.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi
  have hind : Integrable (S.indicator fun _ => (M : ℝ)) volume :=
    (integrableOn_const (hs := (lt_of_le_of_lt hSv ENNReal.ofReal_lt_top).ne)).integrable_indicator₀
      hSnm
  have hpw : ∀ᵐ z, w z ≤ S.indicator (fun _ => (M : ℝ)) z := hae.mono fun z hz => by
    by_cases hm : z ∈ S
    · rwa [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]; exact le_of_not_gt hm
  have hrl : volume.real S ≤ (Real.pi / 4) * (Real.pi * r) ^ (2 * α) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSv).trans (ENNReal.toReal_ofReal (by positivity)).le
  calc ∫ z, w z ≤ ∫ z, S.indicator (fun _ => (M : ℝ)) z := integral_mono_ae hw hind hpw
    _ = (M : ℝ) * volume.real S := by
        rw [integral_indicator₀ hSnm, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (M : ℝ) * (Real.pi / 4) * (Real.pi * r) ^ (2 * α) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrl (Nat.cast_nonneg M)

/-- Bounded-winding isodiametric area ceiling and mandatory high-multiplicity self-overlap of
global maximizers near the critical exponent `α = 1/2`:
1. every `α`-Hölder curve `f : S_r → ℝ²` with `|windingNumber r f z| ≤ M` almost everywhere obeys
   `|enclosedArea r f| ≤ unsignedEnclosedArea r f ≤ M * (π / 4) * (π * r) ^ (2α)`;
2. for every `M : ℕ`, there exists `α_M ∈ (1/2, 1)` such that whenever `α ∈ (1/2, α_M)` and `r > 0`,
   every global maximizer `f` has `windingNumber r f z > M` on a set of positive planar Lebesgue
   measure. -/
theorem holder_bounded_winding_and_self_intersection :
    (∀ (r : ℝ), 0 < r → ∀ α ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ (M : ℕ)
        (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)),
        IsHolderCurve r α f →
        (∀ᵐ z : EuclideanSpace ℝ (Fin 2), |windingNumber r f z| ≤ (M : ℤ)) →
        |enclosedArea r f| ≤ unsignedEnclosedArea r f ∧
          unsignedEnclosedArea r f ≤ (M : ℝ) * (Real.pi / 4) * (Real.pi * r) ^ (2 * α)) ∧
    (∀ M : ℕ, ∃ α_M ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ∀ α ∈ Set.Ioo (1 / 2 : ℝ) α_M, ∀ (r : ℝ), 0 < r →
        ∀ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2), IsHolderMaximizer r α f →
          0 < MeasureTheory.volume
            {z : EuclideanSpace ℝ (Fin 2) | (M : ℤ) < windingNumber r f z}) := by
  refine ⟨fun r hr α hα M f hf hae => ⟨enclosedArea_abs_le_unsigned hr hα.1 hα.2 hf,
    p3_integral_le_of_winding_bound hr hα M hf (holder_winding_abs_integrable hr hα.1 hα.2 hf)
      (fun _ hz => by simp [hz])
      (hae.mono fun _ hz => by rw [← Int.cast_abs]; exact_mod_cast hz)⟩, fun M => ?_⟩
  obtain ⟨δ₁, hδ₁, hlow⟩ := p3_critical_lower (r := 1) zero_lt_one
  set B : ℝ := ((M : ℝ) + 1) * (Real.pi / 4) * Real.pi ^ 2
  have hB : 0 < B := by positivity
  set δ : ℝ := min (min δ₁ (1 / 4)) (1 / (7 * B))
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδB : δ ≤ 1 / (7 * B) := min_le_right _ _
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ (by norm_num)) (by positivity)
  refine ⟨1 / 2 + δ, ⟨by linarith, by linarith⟩,
    fun α hα r hr f hf => pos_iff_ne_zero.mpr fun hzero => ?_⟩
  have hαI : α ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  have h2α1 : 0 < 2 * α - 1 := by linarith [hα.1]
  have hae : ∀ᵐ z, (windingNumber r f z : ℝ) ≤ (M : ℝ) := by
    have hc : ∀ᵐ z, ¬(M : ℤ) < windingNumber r f z := by
      rw [ae_iff]; simpa only [not_not] using hzero
    exact hc.mono fun _ hz => by exact_mod_cast le_of_not_gt hz
  have hle := p3_integral_le_of_winding_bound hr hαI M hf.1
    (holder_winding_integrable hr hαI.1 hαI.2 hf.1) (fun _ hz => by simp [hz]) hae
  have hmx : maxEnclosedArea r α ≤ enclosedArea r f :=
    csSup_le (holder_set_nonempty r α) (by rintro _ ⟨g, hg, rfl⟩; exact hf.2 g hg)
  rw [maxEnclosedArea_scale hr hαI.1 hαI.2] at hmx
  have h1 : maxEnclosedArea 1 α ≤ B := by
    have hu : maxEnclosedArea 1 α ≤ (M : ℝ) * (Real.pi / 4) * Real.pi ^ (2 * α) :=
      le_of_mul_le_mul_left ((hmx.trans hle).trans_eq (by
        rw [Real.mul_rpow Real.pi_pos.le hr.le]; ring)) (Real.rpow_pos_of_pos hr _)
    have hp : Real.pi ^ (2 * α) ≤ Real.pi ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
        (by linarith [hαI.2])).trans_eq (Real.rpow_two _)
    exact hu.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hp
      (by positivity) (by positivity))
  have hgt : (2 / 7 : ℝ) < (2 * α - 1) * maxEnclosedArea 1 α := by
    simpa using hlow α ⟨hα.1, by linarith [hα.2]⟩
  have hlt : (2 * α - 1) * maxEnclosedArea 1 α < 2 / 7 :=
    (mul_le_mul_of_nonneg_left h1 h2α1.le).trans_lt
      ((mul_lt_mul_of_pos_right
        (show 2 * α - 1 < 2 / (7 * B) by
          rw [show 2 / (7 * B) = 2 * (1 / (7 * B)) by ring]; linarith [hα.2])
        hB).trans_eq
        (by field_simp [hB.ne']))
  linarith

end

/-- Sharp polar star-shaped Hölder isoperimetric inequality for `α ∈ [π / 4, 1)` and unconditional
rigidity of constant-speed optimal circles for `α ∈ (π / 4, 1)`. -/
theorem holder_star_shaped_rigidity {r α : ℝ} (hr : 0 < r) (hα : α ∈ Set.Ico (Real.pi / 4) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)}
    (hf : IsHolderCurve r α f) (hstar : IsPolarStarShaped r f) :
    enclosedArea r f ≤ Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ∧ (Real.pi / 4 < α →
        (enclosedArea r f = Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ↔
          ∃ c : EuclideanSpace ℝ (Fin 2),
            IsUniformCircleParam r c (optimalCircleRadius α * r ^ α) f)) :=
  p2_star_shaped_rigidity hr hα hf hstar

end Mathoverflow310957

end
