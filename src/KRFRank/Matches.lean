import KRFRank.LocalRigid
import KRFRank.NormalTransfer
import KRFEternal.Transport
import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor

/-! # Initial curvature data of an isometry germ and of minus the identity -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]


namespace Symmetry
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → M}


local notation "En" => EuclideanSpace ℝ (Fin n)

theorem neg_matches (g : SmoothRiemannianMetric I M) (p : M) :
    Matches g p p (LinearIsometryEquiv.neg ℝ (E := En)).toContinuousLinearEquiv := by
  constructor
  · intro v w
    change g.inner p (-v) (-w) = _
    simp
  · intro a b v
    change radial g p (-a) (-b) (-v) = _
    unfold radial
    rw [← eq_inner_riem,← eq_inner_riem, metricRm04StandardAt_eq_chartRiemannCLM,
      metricRm04StandardAt_eq_chartRiemannCLM]
    simp

theorem iso_matches (ha : ∀ᶠ x in 𝓝 p, IsoAt g x a) :
    ∃ L : En ≃L[ℝ] En, Matches g p (a p) L ∧
      L.toContinuousLinearMap = (mfderiv I I a p : En →L[ℝ] En) := by
  have hi := ha.self_of_nhds.1
  let L : En ≃L[ℝ] En := hi.mfderivToContinuousLinearEquiv (by decide)
  refine ⟨L,⟨fun z w => (ha.self_of_nhds.2 z w).symm,?_⟩,rfl⟩
  obtain ⟨Φ,hx,hΦ⟩ := hi
  obtain ⟨W,hw,ho,hp⟩ := mem_nhds_iff.mp (ha.and (Φ.open_source.mem_nhds hx))
  let O : Opens M := ⟨W,ho⟩
  have hv (x) (h : x ∈ W) : a =ᶠ[𝓝 x] (Φ : M → M) :=
    eventually_of_mem (ho.mem_nhds h) (fun _ hy => hΦ (hw hy).2)
  have hd (x) (h : x ∈ W) :
      (mfderiv I I a x : En →L[ℝ] En) = mfderiv I I Φ x := (hv x h).mfderiv_eq
  have hh (x : M) (h : x ∈ W) (v w : TangentSpace I x) :
      g.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
    let F (y : M) (D : En →L[ℝ] En) := g.inner y (D v) (D w)
    exact ((hw h).1.2 v w).trans (congrArg₂ F (hv x h).self_of_nhds (hd x h))
  intro u v w
  let K (y : M) (D : En →L[ℝ] En) := radial g y (D u) (D v) (D w)
  refine (congrArg₂ K (hv p hp).self_of_nhds (hd p hp)).trans ?_
  have hR := tensor_local_pullback g g Φ O (fun _ hy => (hw hy).2) hh ⟨p,hp⟩ v w w u
  rw [eq_inner_riem,eq_inner_riem] at hR
  exact hR.symm

end Symmetry
end AncientKRF
end
