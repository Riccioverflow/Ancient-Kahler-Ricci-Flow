import KRFRank.PlaneJets
import KRFRank.PlaneCubic
import KRFRank.GradientCancellation

/-! # Evolution of the product of Ricci curvatures on two complex lines -/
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

namespace TwoPlanes
open Harnack Harnack.Height Harnack.Jets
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
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}

/-- A scalar quantity defined even where the two eigenvalues coincide. -/
def productDensity (F : AncientFlow I M) (s : ℝ) (p : M) : ℝ := density (F.S.metric s) p

theorem density_jet (h : F.KappaSolution J κ) (ht : t < 0)
    (hd : Module.finrank ℝ E = 4) {e : Fin 4 → TangentSpace I x}
    (he : ProductAt (F.S.metric t) J x e) (hv : VanishingMixed (F.S.metric t) x e) :
    ScalarJet F.S t x (productDensity F) (F.S.scalar t x * productDensity F t x) := by
  have hs := jet_square (scalar_jet h ht x)
  have hr := (ricci_jet F ht x).weight (fun _ => -2) (hasDerivAt_const t (-2 : ℝ))
  have heq : productDensity F = (fun s y => (F.S.scalar s y)^2 + -2 * ricciNorm F.S s y) := by
    funext s y
    rw [neg_mul,← sub_eq_add_neg]
    rfl
  have hg : (F.S.metric t).inner x (gradientFun (F.S.metric t) (F.S.scalar t) x)
      (gradientFun (F.S.metric t) (F.S.scalar t) x) = 2 * ricciGradSq F.S t x :=
    hv.gradient_eq he.toAdapted hd
  have hq : 4 * F.S.scalar t x * ricciNorm F.S t x - 8 * ricciReact F.S t x =
      F.S.scalar t x * productDensity F t x := he.reaction_identity hd
  rw [← hq,heq]
  convert hs.add hr using 1
  rw [hg]
  ring

end TwoPlanes
end AncientKRF
end
