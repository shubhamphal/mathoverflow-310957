module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow310957

noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i.val = 0 then x else y)

def circleOfRadius (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = r}

noncomputable def circlePathDist (r : ℝ) (x y : circleOfRadius r) : ℝ :=
  r * InnerProductGeometry.angle x.1 y.1

def IsHolderCurve (r α : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x y : circleOfRadius r, ‖f x - f y‖ ≤ circlePathDist r x y ^ α

def IsAngularLift (r : ℝ) (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc 0 (2 * Real.pi)) ∧
    ∀ t ∈ Set.Icc 0 (2 * Real.pi), ∀ x : circleOfRadius r,
      x.1 = planeVec (r * Real.cos t) (r * Real.sin t) →
      f x - z = ‖f x - z‖ • planeVec (Real.cos (φ t)) (Real.sin (φ t))

def HasWindingNumber (r : ℝ) (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (k : ℤ) : Prop :=
  z ∉ Set.range f ∧
    ∃ φ : ℝ → ℝ, IsAngularLift r f z φ ∧
      φ (2 * Real.pi) - φ 0 = 2 * Real.pi * (k : ℝ)

noncomputable def windingNumber (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  @dite ℤ (∃ k : ℤ, HasWindingNumber r f z k) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

noncomputable def enclosedArea (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 2), (windingNumber r f z : ℝ)

noncomputable def unsignedEnclosedArea (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 2), |(windingNumber r f z : ℝ)|

def MapsOntoCircle (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
    0 < R ∧ Set.range f = {p : EuclideanSpace ℝ (Fin 2) | ‖p - c‖ = R}

def MapsIntoCircle (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
    0 ≤ R ∧ Set.range f ⊆ {p : EuclideanSpace ℝ (Fin 2) | ‖p - c‖ = R}

def IsUniformCircleParam (r : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ φ₀ : ℝ, ∀ (t : ℝ) (x : circleOfRadius r),
    x.1 = planeVec (r * Real.cos t) (r * Real.sin t) →
    f x = c + R • planeVec (Real.cos (t + φ₀)) (Real.sin (t + φ₀))

def IsPolarStarShaped (r : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (φ₀ : ℝ) (ρ : ℝ → ℝ),
    Continuous ρ ∧ Function.Periodic ρ (2 * Real.pi) ∧ (∀ t : ℝ, 0 ≤ ρ t) ∧
      ∀ (t : ℝ) (x : circleOfRadius r),
        x.1 = planeVec (r * Real.cos t) (r * Real.sin t) →
        f x = c + ρ t • planeVec (Real.cos (t + φ₀)) (Real.sin (t + φ₀))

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

noncomputable def optimalCircleRadius (α : ℝ) : ℝ :=
  sInf {q : ℝ | ∃ θ ∈ Set.Ioc 0 Real.pi, q = θ ^ α / (2 * Real.sin (θ / 2))}

noncomputable def sincSqConst : ℝ :=
  ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u / u) ^ 2

noncomputable def maxEnclosedArea (r α : ℝ) : ℝ :=
  sSup {A : ℝ | ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
    IsHolderCurve r α f ∧ A = enclosedArea r f}

def IsHolderMaximizer (r α : ℝ)
    (f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsHolderCurve r α f ∧
    ∀ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
      IsHolderCurve r α g → enclosedArea r g ≤ enclosedArea r f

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
    maxEnclosedArea r α = r ^ (2 * α) * maxEnclosedArea 1 α := by
  sorry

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
  sorry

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
  sorry

theorem holder_circle_never_optimal {r α : ℝ} (hr : 0 < r) (hα : α ∈ Set.Ioo (1 / 2) 1) :
    ∃ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2), IsHolderCurve r α g ∧
        Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) < enclosedArea r g ∧
        ∀ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
          IsHolderCurve r α f → MapsIntoCircle r f → enclosedArea r f < enclosedArea r g ∧
              unsignedEnclosedArea r f < enclosedArea r g := by
  sorry

theorem holder_isoperimetric_circle_disproof : ¬ (∀ (r α : ℝ), 0 < r → 1 / 2 < α → α < 1 →
      ∃ f : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
        IsHolderCurve r α f ∧ MapsOntoCircle r f ∧
          ∀ g : circleOfRadius r → EuclideanSpace ℝ (Fin 2),
            IsHolderCurve r α g → enclosedArea r g ≤ enclosedArea r f) := by
  sorry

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
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.pi * r ^ 2))) := by
  sorry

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
            x.1 = planeVec (r * Real.cos t) (r * Real.sin t) → f x = g t) := by
  sorry

theorem planar_isodiametric_bieberbach {D : ℝ} (hD : 0 ≤ D)
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ D) :
    MeasureTheory.volume E ≤ ENNReal.ofReal (Real.pi / 4 * D ^ 2) := by
  sorry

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
  sorry

theorem holder_star_shaped_rigidity {r α : ℝ} (hr : 0 < r) (hα : α ∈ Set.Ico (Real.pi / 4) 1)
    {f : circleOfRadius r → EuclideanSpace ℝ (Fin 2)}
    (hf : IsHolderCurve r α f) (hstar : IsPolarStarShaped r f) :
    enclosedArea r f ≤ Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ∧ (Real.pi / 4 < α →
        (enclosedArea r f = Real.pi * optimalCircleRadius α ^ 2 * r ^ (2 * α) ↔
          ∃ c : EuclideanSpace ℝ (Fin 2),
            IsUniformCircleParam r c (optimalCircleRadius α * r ^ α) f)) := by
  sorry

end Mathoverflow310957

end
