import FullKRF.ProductDerivative

/-! # The complex structure of the pullback in product coordinates -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


open Whole
variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

namespace Factorwise
variable (c : Factorwise Q D)

variable {i : ℕ} {x : c.W}

def Rotation (i : ℕ) (x : c.W) (v w : TangentSpace c.model x) : Prop :=
  c.deriv i x w = (c.src i).J (c.forward i x) (c.deriv i x v)

theorem deriv_bijective (hx : x ∈ (c.chart i).source) : Function.Bijective (c.deriv i x) := by
  have h := PartialDiffeomorph.isLocalDiffeomorphAt c.model (𝓡 n) ∞ (c.productChart i) (x := x) hx
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

theorem compact_rotation (hx : x ∈ (c.chart i).source) (j : Fin c.I.k)
    (h : c.Agrees i j (x.1 j)) {v w : TangentSpace c.model x} (hr : c.Rotation i x v w) :
    c.component j x w = (c.conv j).L i (x.1 j) (c.component j x v) := by
  have hd := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 (c.I.dim j)) (𝓡 (c.leaf i j).d)
    ∞ (c.φ i j) (x := x.1 j) (hx j)
  apply (hd.mfderivToContinuousLinearEquiv (by simp)).injective
  let T := mfderiv (𝓡 (c.I.dim j)) (𝓡 (c.leaf i j).d) (c.φ i j) (x.1 j)
  change T (c.component j x w) = T ((c.conv j).L i (x.1 j) (c.component j x v))
  refine (c.deriv_component hx j w).symm.trans (Eq.trans ?_ (h.2 _).symm)
  unfold Rotation at hr
  rw [hr]
  have he := (c.coord i).compact_complex (c.I.idx i j) (c.forward i x) (c.deriv i x v)
  refine he.trans ?_
  change (c.data i).K (c.I.idx i j) (c.projection i j (c.forward i x))
    (mfderiv (𝓡 n) (𝓡 (c.leaf i j).d) (c.projection i j) (c.forward i x) (c.deriv i x v)) = _
  rw [c.deriv_component hx j v,c.forward_proj]

theorem flat_rotation (hx : x ∈ (c.chart i).source)
    {v w : TangentSpace c.model x} (hr : c.Rotation i x v w) : w.2 = Complex.I • v.2 := by
  unfold Rotation at hr
  rw [← c.deriv_flat hx w,hr,(c.coord i).flat_complex,c.deriv_flat hx v]

theorem pull_complex (hx : x ∈ (c.chart i).source) (h : ∀ j, c.Agrees i j (x.1 j))
    (v : TangentSpace c.model x) :
    ∃! w, c.Rotation i x v w ∧ w.2 = Complex.I • v.2 ∧ ∀ j,
      c.component j x w = (c.conv j).L i (x.1 j) (c.component j x v) := by
  obtain ⟨w,hw⟩ := (c.deriv_bijective hx).2 ((c.src i).J (c.forward i x) (c.deriv i x v))
  exact ⟨w,⟨hw,c.flat_rotation hx hw,fun j => c.compact_rotation hx j (h j) hw⟩,
    fun z hz => (c.deriv_bijective hx).1 (hz.1.trans hw.symm)⟩

end Factorwise

end Paper
end AncientKRF
end
