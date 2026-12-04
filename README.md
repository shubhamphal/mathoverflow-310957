# The Planar Holder Isoperimetric Problem: Non-Optimality of Circles, Fractal Extremals, and Star-Shaped Rigidity

This repository contains a complete, self-contained Lean 4 (`leanprover/lean4:v4.35.0-rc2` with
Mathlib `v4.35.0-rc2`) resolution of the planar Holder isoperimetric problem posed by `mdr` on
MathOverflow ([question 310957](https://mathoverflow.net/questions/310957), September 19, 2018),
together with a full variational, harmonic-analytic, fractal-regularity, isodiametric, and
star-shaped circle-rigidity theory of enclosed area for `alpha`-Holder loops in the plane.

## Problem Statement and Main Results

Let `S_r = {x in R^2 | ||x|| = r}` (`r > 0`) carry its intrinsic geodesic path metric
`d(x, y) = r * theta`, where `theta in [0, pi]` is the angle between `x` and `y`, and let
`alpha in (1/2, 1)`. Consider all mappings `f : S_r -> R^2` satisfying `||f(x) - f(y)|| <= d(x, y)^alpha`
for all `x, y in S_r` (with no further regularity assumptions), with enclosed area given by the
two-dimensional Lebesgue integral over `R^2` of the topological winding number `w_f(z)`. The
question asks which admissible mappings maximize enclosed area and whether the maximum is achieved
by a circle of `(r, alpha)`-dependent radius.

We prove unconditionally in [`Mathoverflow310957.lean`](Mathoverflow310957.lean) that **no circle
is ever optimal** for any `r > 0` and any `alpha in (1/2, 1)` (disproving the circle-maximizer
claim in `Mathoverflow310957.holder_circle_never_optimal` at
[`#L5559`](Mathoverflow310957.lean#L5559) and
`Mathoverflow310957.holder_isoperimetric_circle_disproof` at
[`#L5575`](Mathoverflow310957.lean#L5575)), and establish:

- **Winding well-posedness, Parseval-Green formula, and scaling**: every admissible `f` is
  continuous with planar-null image `f(S_r)`, integrable signed and unsigned winding numbers, and
  absolutely convergent Fourier enclosed area `A_r(f) = pi * sum_{k in Z} k * |f_hat(k)|^2`, with
  `A_max(r, alpha) = r^(2*alpha) * A_max(1, alpha)`.
- **Exact circular subproblem and strict unimodality**: among all admissible maps into any circle
  (of arbitrary degree and speed), the sharp signed and unsigned maximum is
  `pi * R_*(alpha)^2 * r^(2*alpha)` where `R_*(alpha) = theta_*(alpha)^alpha / (2 sin(theta_*(alpha)/2))`
  for the unique root `theta_*(alpha) in (0, pi)` of `(theta/2) cos(theta/2) = alpha sin(theta/2)`,
  attained exclusively by positively oriented constant-speed circles; `pi * R_*(alpha)^2` is
  strictly unimodal on `(1/2, 1)`, peaking at `alpha_0 = (1/2) cot(1/2)` with
  `pi / (4 sin^2(1/2)) > pi` and converging to `pi` as `alpha -> 1-`.
- **Epicyclic non-optimality, global attainment, endpoint asymptotics, and fractal extremals**:
  high-frequency epicyclic perturbations strictly beat `pi * R_*(alpha)^2 * r^(2*alpha)` for every
  `r > 0` and `alpha in (1/2, 1)`; `|A_r(f)| <= pi^(2*alpha) r^(2*alpha) / (2 I_0 (2*alpha - 1))`;
  global maximizers exist for every `(r, alpha)`, satisfy
  `(2/7) r < (2*alpha - 1) A_max(r, alpha) <= (1 + eps) r` as `alpha -> (1/2)+` and
  `A_max(r, alpha) -> pi r^2` as `alpha -> 1-`, achieve local unit `alpha`-Holder saturation on
  every open arc, and are nowhere locally `C^(0, beta)` (`beta > alpha`), Lipschitz, or `C^1`.
- **Isodiametric ceiling, forced high winding, and star-shaped circle rigidity**: Bieberbach's
  planar inequality `|E| <= (pi/4) D^2` bounds a.e. `M`-bounded winding loops by
  `M (pi/4) (pi r)^(2*alpha)`, forcing `{w_f > M}` to have positive measure for every maximizer
  near `alpha = 1/2`; in contrast, among polar star-shaped admissible curves, constant-speed
  optimal circles maximize enclosed area throughout `alpha in [pi/4, 1)` (uniquely on `(pi/4, 1)`).

## Repository Layout

- [`Mathoverflow310957.lean`](Mathoverflow310957.lean) -- main Lean 4 library (7,811 lines; 4
  public Mathlib imports; 18 public definitions, 10 exported theorems, and 231 private helper
  declarations in namespace `Mathoverflow310957`).
- [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), and
  [`comparator.json`](comparator.json) -- standalone challenge interface and Lean 4 `comparator`
  configuration (`enable_nanoda: true`) covering all 10 exported theorems.
- [`paper/mathoverflow_310957.tex`](paper/mathoverflow_310957.tex) and
  [`paper/mathoverflow_310957.pdf`](paper/mathoverflow_310957.pdf) -- self-contained 23-page AMS
  exposition with complete proofs, numerical table, and Lean declaration cross-reference.
- [`formalization.yaml`](formalization.yaml) -- machine-validated `v0.4` metadata and alignment
  manifest, checked by `scripts/validate-formalization.rb` and `test/validate_formalization_test.rb`.
- [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain),
  [`lake-manifest.json`](lake-manifest.json), and [`docbuild/`](docbuild/lakefile.toml) -- pinned
  Lake build and `doc-gen4` configuration for `leanprover/lean4:v4.35.0-rc2`.
- [`LICENSE`](LICENSE) -- Apache License, Version 2.0.

## Public Definitions

| Declaration | Line | Role |
| :--- | ---: | :--- |
| `Mathoverflow310957.planeVec` | [`#L20`](Mathoverflow310957.lean#L20) | Two-dimensional Euclidean vector `(x, y)` in `EuclideanSpace R (Fin 2)` |
| `Mathoverflow310957.circleOfRadius` | [`#L24`](Mathoverflow310957.lean#L24) | Circle `S_r = {x in R^2 | ||x|| = r}` centered at the origin |
| `Mathoverflow310957.circlePathDist` | [`#L29`](Mathoverflow310957.lean#L29) | Intrinsic geodesic path metric `d(x, y) = r * angle(x, y)` on `S_r` |
| `Mathoverflow310957.IsHolderCurve` | [`#L34`](Mathoverflow310957.lean#L34) | Admissibility condition `||f x - f y|| <= d(x, y)^alpha` for all `x, y in S_r` |
| `Mathoverflow310957.IsAngularLift` | [`#L39`](Mathoverflow310957.lean#L39) | Continuous angular lift `phi : [0, 2*pi] -> R` of `f - z` |
| `Mathoverflow310957.HasWindingNumber` | [`#L47`](Mathoverflow310957.lean#L47) | Topological winding-number predicate `phi(2*pi) - phi(0) = 2*pi*k` |
| `Mathoverflow310957.windingNumber` | [`#L54`](Mathoverflow310957.lean#L54) | Topological winding number `w_f(z)` in `Z` (`0` on `f(S_r)`) |
| `Mathoverflow310957.enclosedArea` | [`#L62`](Mathoverflow310957.lean#L62) | Signed enclosed area `int_{R^2} w_f(z) dz` |
| `Mathoverflow310957.unsignedEnclosedArea` | [`#L68`](Mathoverflow310957.lean#L68) | Unsigned enclosed area `int_{R^2} |w_f(z)| dz` |
| `Mathoverflow310957.MapsOntoCircle` | [`#L73`](Mathoverflow310957.lean#L73) | Surjective circle-image predicate `range f = {p | ||p - c|| = R}` (`R > 0`) |
| `Mathoverflow310957.MapsIntoCircle` | [`#L80`](Mathoverflow310957.lean#L80) | Circle-containment predicate `range f <= {p | ||p - c|| = R}` (`R >= 0`) |
| `Mathoverflow310957.IsUniformCircleParam` | [`#L87`](Mathoverflow310957.lean#L87) | Positively oriented constant-speed circle parameterization |
| `Mathoverflow310957.IsPolarStarShaped` | [`#L95`](Mathoverflow310957.lean#L95) | Continuous `2*pi`-periodic polar star-shaped loop `c + rho(t) e^{i(t + phi_0)}` |
| `Mathoverflow310957.loopFourierCoeff` | [`#L105`](Mathoverflow310957.lean#L105) | Complex Fourier coefficient `f_hat(k)` (`k in Z`) |
| `Mathoverflow310957.optimalCircleRadius` | [`#L117`](Mathoverflow310957.lean#L117) | Optimal unit-scale circular radius `R_*(alpha) = inf_{0 < theta <= pi} theta^alpha / (2 sin(theta/2))` |
| `Mathoverflow310957.sincSqConst` | [`#L121`](Mathoverflow310957.lean#L121) | Integral constant `I_0 = int_0^{pi/2} (sin u / u)^2 du` |
| `Mathoverflow310957.maxEnclosedArea` | [`#L125`](Mathoverflow310957.lean#L125) | Extremal enclosed area `A_max(r, alpha) = sup {enclosedArea r f | IsHolderCurve r alpha f}` |
| `Mathoverflow310957.IsHolderMaximizer` | [`#L130`](Mathoverflow310957.lean#L130) | Global maximizer predicate in `IsHolderCurve r alpha` |

## Exported Theorems

| Declaration | Line | Role |
| :--- | ---: | :--- |
| `Mathoverflow310957.holder_loop_well_posed_and_parseval_green` | [`#L4566`](Mathoverflow310957.lean#L4566) | Continuity, zero planar measure of range, `L^1` winding integrability, Parseval-Green Fourier area formula, translation invariance, and `r^(2*alpha)` scaling |
| `Mathoverflow310957.holder_circle_subproblem` | [`#L5188`](Mathoverflow310957.lean#L5188) | Unique root `theta_*(alpha)` of `(theta/2) cos(theta/2) = alpha sin(theta/2)`, closed-form `optimalCircleRadius`, sharp signed/unsigned circular bound `pi * R_*(alpha)^2 * r^(2*alpha)`, and iff circle rigidity |
| `Mathoverflow310957.optimal_circle_area_unimodal` | [`#L5290`](Mathoverflow310957.lean#L5290) | Strict unimodality of `pi * R_*(alpha)^2` peaking at `alpha_0 = (1/2) cot(1/2)` with `pi / (4 sin^2(1/2)) > pi`, value at `pi/4`, and limit `pi` as `alpha -> 1-` |
| `Mathoverflow310957.holder_circle_never_optimal` | [`#L5559`](Mathoverflow310957.lean#L5559) | For all `r > 0` and `alpha in (1/2, 1)`, existence of an admissible loop strictly beating the signed and unsigned enclosed area of every admissible curve mapping into any circle |
| `Mathoverflow310957.holder_isoperimetric_circle_disproof` | [`#L5575`](Mathoverflow310957.lean#L5575) | Unconditional disproof of the planar Holder circle-maximizer claim (MathOverflow 310957) |
| `Mathoverflow310957.holder_isoperimetric_bounds_and_attainment` | [`#L7053`](Mathoverflow310957.lean#L7053) | Spectral upper bound `pi^(2*alpha) r^(2*alpha) / (2 I_0 (2*alpha - 1))`, Arzela-Ascoli global maximizer attainment, critical `(2*alpha - 1)^(-1)` blow-up as `alpha -> (1/2)+`, and limit `pi r^2` as `alpha -> 1-` |
| `Mathoverflow310957.holder_maximizer_nowhere_smooth` | [`#L7528`](Mathoverflow310957.lean#L7528) | Local unit `alpha`-Holder saturation and nowhere local `C^(0, beta)` (`beta > alpha`), Lipschitz, or `C^1` regularity of every global maximizer on any nonempty open arc |
| `Mathoverflow310957.planar_isodiametric_bieberbach` | [`#L7641`](Mathoverflow310957.lean#L7641) | Sharp planar Bieberbach isodiametric inequality `volume E <= (pi/4) D^2` for diameter `<= D` |
| `Mathoverflow310957.holder_bounded_winding_and_self_intersection` | [`#L7739`](Mathoverflow310957.lean#L7739) | Multiplicity bound `M (pi/4) (pi r)^(2*alpha)` for a.e. `M`-bounded winding and forced positive-measure `{windingNumber > M}` near `alpha = 1/2` for every `M in N` |
| `Mathoverflow310957.holder_star_shaped_rigidity` | [`#L7800`](Mathoverflow310957.lean#L7800) | Sharp circular optimality `enclosedArea r f <= pi * R_*(alpha)^2 * r^(2*alpha)` for polar star-shaped admissible curves on `[pi/4, 1)` and iff circle rigidity on `(pi/4, 1)` |

## Verification

Build and verify with Lake on `leanprover/lean4:v4.35.0-rc2`:

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow310957.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

All 10 exported theorems compile with zero warnings under `-DwarningAsError=true` and
`linter.mathlibStandardSet` at the default 200,000-heartbeat budget, contain no `sorry`, `axiom`,
`native_decide`, or `set_option`, and depend only on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`.

## Authors and License

- **Authors**: Shubham Milind Phal and Gemini (Google DeepMind)
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE))
