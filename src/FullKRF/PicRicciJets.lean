import FullKRF.PicRicciMotion
import FullKRF.PicGeodesic
import FullKRF.RealMinimum
import KRFRank.RicciMaxHessian
import KRFSplitting.Spatial

/-! # Scalar evolution and Ricci Hessians in parallel directions -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₙ" => (𝓡 n)
variable {γ : ℝ → M} {f : M → ℝ}

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Family

theorem scalar_regular (F : AncientFlow Iₙ M) (ht : t < 0) (x : M) :
    Regular (F.S.metric t) x (F.S.scalar t) := by
  have hr := (smoothOfSolution F.S F.onPast).scalarRegular
  exact ⟨Eventually.of_forall (hr.scalar_space t ht.le),hr.scalar_grad t ht.le x⟩

theorem scalar_rate (F : AncientFlow Iₙ M) (ht : t < 0) (x : M) :
    HasDerivAt (fun s => metricScalarAt (F.S.metric s) x)
      (laplacian (leviCivitaConnection (F.S.metric t)) (F.S.metric t) (F.S.scalar t) x +
        2 * ricciNorm F.S t x) t := by
  exact (scalarEvolutionEquationOn_of_isSolutionOn F.S F.onPast ⟨t,ht⟩ x).hasDerivAt
    (Iic_mem_nhds ht)

omit [SigmaCompactSpace M]

def hessRic (G : SmoothRiemannianMetric Iₙ M) (x : M) (r a : TangentSpace Iₙ x) :=
  metricNabla0S G (metricNabla0S G (metricRicci G)) x
    (metricTraceInput (I := Iₙ) r r (vec2 a a))

theorem second_ric (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    {A : ∀ t, TangentSpace Iₙ (γ t)} (ha : fixed G γ A) :
    AtSecond (fun s => ricciTensor G (γ s) (A s) (A s))
      (hessRic G (γ 0) (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)) (A 0)) := by
  let V : Fin 2 → ∀ t, TangentSpace Iₙ (γ t) := fun _ => A
  have hV : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Stationary G γ (V i) t := ha.mono (fun _ ht _ => ht)
  have h := stationary_second_two (metricRicci G) hγ hgeo V hV
  have hv (t) : (fun i => V i t) = vec2 (I := Iₙ) (A t) (A t) := by
    funext i; fin_cases i <;> rfl
  simp only [hv,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at h
  exact h

theorem sum_ric {S : SolutionFamily (I := 𝓡 n) (M := M)}
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    (a : Tx) :
    ∑ i, hessRic (S.metric t) x (e i) a = lapRic S t x a a := by
  rw [lapRic_rough]
  change _ = roughLap0SField (S.metric t) (metricRicci (S.metric t)) x (vec2 a a)
  unfold roughLap0SField covDiv0SField
  rw [metricTraceFirstTwoField_apply_orthonormal_basis _ e he]
  rfl

end Isotropic

end Paper
end AncientKRF
end
