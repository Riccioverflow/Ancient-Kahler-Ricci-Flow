import KRFMin.Solve
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.DerivativeRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Minimum
variable [SigmaCompactSpace M]
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets Ancient DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

local notation "TV" => I.prod 𝓘(ℝ,E)

theorem Positive.joint (hp : Positive S) (h : EternalKappaSolution S J κ) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) TV ∞ (fun z : ℝ × M =>
      (⟨z.2, vector S z.1 z.2⟩ : TangentBundle I M)) := by
  have inv := ContMDiffOn.clm_bundle_inverse (𝕜 := ℝ) (I := I)
    (J := (𝓘(ℝ,ℝ).prod I)) (F₁ := E) (F₂ := E)
    (V₁ := TangentSpace I) (V₂ := TangentSpace I (M := M))
    (b := Prod.snd) (φ := fun p : ℝ × M => ricciSharp (S.metric p.1) p.2)
    (ricciSharp_family_contMDiffOn S h.solution) (fun p _ => hp.invertible p.1 p.2)
  have grad := h.solution.smoothMetric.gradient_joint_contMDiffOn
    (f := fun z : ℝ × M => S.scalar z.1 z.2) (scalar_joint S h.solution)
  have both := inv.clm_bundle_apply grad
  have c : ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun _ : ℝ × M => (1/2 : ℝ))
      (univ ×ˢ univ) := contMDiffOn_const
  have m := c.smul_bundle both
  rw [univ_prod_univ,contMDiffOn_univ] at m
  exact m

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem norm_term (h : EternalKappaSolution S J κ)
    {V W : ℝ → (y : M) → TangentSpace I y}
    (hv : ContMDiff (𝓘(ℝ,ℝ).prod I) TV ∞ (fun z : ℝ × M => (⟨z.2,V z.1 z.2⟩ : TangentBundle I M)))
    (hw : ContMDiff (𝓘(ℝ,ℝ).prod I) TV ∞ (fun z : ℝ × M => (⟨z.2,W z.1 z.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M => (S.metric z.1).inner z.2 (V z.1 z.2) (W z.1 z.2)) := by
  have a := h.smooth
  rw [JointSmooth,univ_prod_univ,contMDiffOn_univ] at a
  have b := ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ) (b := Prod.snd)
    (ψ := fun z : ℝ × M => (S.metric z.1).inner z.2)
    (v := fun z => V z.1 z.2) (w := fun z => W z.1 z.2) a hv hw
  intro z
  have j := b z
  rw [Bundle.contMDiffAt_totalSpace_iff] at j
  exact j.2

theorem Positive.smooth (hp : Positive S) (h : EternalKappaSolution S J κ) :
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M => least S z.1 z.2) := by
  have q := S.scalar_time_deriv_contMDiffOn h.solution
  have r := ricciSharp_family_contMDiffOn S h.solution
  change ContMDiffOn _ _ _ _ (univ ×ˢ univ) at q r
  rw [univ_prod_univ,contMDiffOn_univ] at q r
  have mv := hp.joint h
  have n := norm_term h (V := fun t y => ricciSharp (S.metric t) y (vector S t y))
    (W := vector S) (r.clm_bundle_apply mv) mv
  have l : (fun z : ℝ × M => least S z.1 z.2) = fun z =>
      deriv (fun t => S.scalar t z.2) z.1 -
        2 * (S.metric z.1).inner z.2 (ricciSharp (S.metric z.1) z.2 (vector S z.1 z.2))
          (vector S z.1 z.2) := by
    funext z
    rw [least,traceValue,hp.stationary,inner_ricciSharp]
    ring
  rw [l]
  exact q.sub (contMDiff_const.mul n)


end Harnack.Minimum
end AncientKRF
