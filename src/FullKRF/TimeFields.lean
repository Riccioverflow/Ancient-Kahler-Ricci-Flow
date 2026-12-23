import FullKRF.PushSymmetric
import DifferentialGeometry.Geometry.Connection.Product
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Time and space derivatives of a smooth family of maps -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
omit [SigmaCompactSpace M]
attribute [local instance] localTwo localOne
variable {w : ∀ z, TangentSpace (𝓡 d) (f z)} {x : M}
open Function

open DifferentialGeometry.Geometry.VectorField
variable {A : ℝ × M → N}


def clockField : SmoothField 𝓘(ℝ) ℝ where
  toFun := fun _ => (1 : ℝ)
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

def timeAxis (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] : SmoothField ((𝓘(ℝ)).prod (𝓡 n)) (ℝ × M) :=
  productVectorField clockField 0

def spaceAxis (X : SmoothField (𝓡 n) M) : SmoothField ((𝓘(ℝ)).prod (𝓡 n)) (ℝ × M) :=
  productVectorField 0 X

def velocity (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (A : ℝ × M → N) (t : ℝ) (x : M) : TangentSpace (𝓡 d) (A (t,x)) :=
  push (n := d) ((𝓘(ℝ)).prod (𝓡 n)) A (timeAxis n M) (t,x)

omit [T2Space M] [T2Space N] in
omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 d) ∞ N] in
theorem slice_smooth (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) (t : ℝ) :
    ContMDiff (𝓡 n) (𝓡 d) ∞ (fun z => A (t,z)) :=
  hA.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space M] [T2Space N] in
theorem velocity_along (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) (t : ℝ) :
    Along (n := d) (𝓡 n) (fun z => A (t,z)) (velocity (d := d) n A t) := by
  have hp := push_along hA (timeAxis n M)
  unfold Along at hp
  exact hp.comp (contMDiff_const.prodMk contMDiff_id)

omit [T2Space M] [T2Space N] in
omit [IsManifold (𝓡 d) ∞ N] in
theorem push_slice (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) (X : SmoothField (𝓡 n) M) (t : ℝ) (x : M) :
    push (n := d) (𝓡 n) (fun z => A (t,z)) X x =
      push (n := d) ((𝓘(ℝ)).prod (𝓡 n)) A (spaceAxis X) (t,x) := by
  have hs : ContMDiff (𝓡 n) ((𝓘(ℝ)).prod (𝓡 n)) ∞ (fun z : M => (t,z)) := contMDiff_const.prodMk contMDiff_id
  change mfderiv (𝓡 n) (𝓡 d) (A ∘ (fun z : M => (t,z))) x (X x) = _
  rw [mfderiv_comp x (hA.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _),
    mfderiv_prod_right]
  rfl

end FormPower

end Paper
end AncientKRF
end
