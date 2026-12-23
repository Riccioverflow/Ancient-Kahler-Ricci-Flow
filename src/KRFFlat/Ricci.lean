import KRFFlat.Global
import KRFFields.Spanning
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

/-! # The global parallel fields of each slice of the simply connected flow. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}
open DifferentialGeometry.Geometry.Curvature

variable [SimplyConnectedSpace M] {g : SmoothRiemannianMetric I M}

theorem ParallelRicciKernel.extends_null (par : ParallelRicciKernel g J)
    (hk : IsKahler g J) : ExtendsNullVectors g := by
  obtain ⟨K,he,_,null,_,inv⟩ := par.kernel
  have curv : Flat.Nullity g K.fiber := by
    intro x v hv a b
    apply inner_ext_at g x
    intro w
    have z := (null x v).mp hv w a b
    rw [(hk.identities x).pair, paperRm, eq_inner_riem, neg_eq_zero] at z
    rw [g.symm x _ w, g.symm x 0 w, map_zero]
    exact z
  intro x v hv
  obtain ⟨X,hx,hp,_⟩ := Flat.global_parallel (g := g) (K := K.fiber) inv curv
    (fun p q => (K.finrank_fiber p).trans (K.finrank_fiber q).symm)
    x v (by rwa [he])
  exact ⟨X,hx,hp⟩

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem EternalKappaSolution.common_kernel (h : EternalKappaSolution S J κ) :
    CommonKernel S :=
  h.common_of_extension fun t => (h.ricci_rank.2.2 t).extends_null (h.kahler t)

end AncientKRF
