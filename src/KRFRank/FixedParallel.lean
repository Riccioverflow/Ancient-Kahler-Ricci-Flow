import KRFRank.PairTransport
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.LocalIsometry

/-! # Operations on parallel fields along the fixed locus -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

omit [I.Boundaryless] [T2Space M] in
theorem parallel_add (hu : Stationary g γ U t) (hv : Stationary g γ V t) :
    Stationary g γ (fun s => U s + V s) t := by
  constructor
  · rw [chartRepAt_add]
    exact hu.1.add hv.1
  rw [covDerivAlong_add g γ U V t hu.1 hv.1,hu.2,hv.2,add_zero]

omit [I.Boundaryless] [T2Space M] in
theorem parallel_mul (c : ℝ) (hu : Stationary g γ U t) :
    Stationary g γ (fun s => c • U s) t := by
  constructor
  · rw [chartRepAt_smul]
    exact hu.1.const_smul c
  rw [covDerivAlong_smul,hu.2,smul_zero]

theorem fixed_parallel (hu : Stationary g γ U t)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I I A x v) (mfderiv I I A x w) = g.inner x v w)
    (hh : ∀ s, A (γ s) = γ s) (hγ : MDifferentiableAt Iᵣ I γ t) :
    Stationary g γ (fun s => (mfderiv I I A (γ s) (U s) : E)) t := by
  let W (s : ℝ) : E := mfderiv I I A (γ s) (U s)
  have h : Stationary g (fun s => A (γ s)) (fun s => W s) t := by
    refine ⟨Naturality.differentiableAt_chartRepAt_partialDiffeomorph_comp
      A.toPartialDiffeomorph γ U (mem_univ _) hγ hu.1,?_⟩
    exact (covDerivAlong_eq_zero_iff_of_is_local_isometry g g A.toPartialDiffeomorph
      (fun x _ => ha x) γ U (mem_univ _) hγ hu.1).mp hu.2
  let H (c : ℝ → M) := Stationary g c (fun s => W s) t
  exact (congrArg H (funext hh)).mp h

end AncientKRF.Soliton
end
