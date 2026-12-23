import FullKRF.RealLocalQuotient
import Mathlib.Analysis.Convex.Contractible

/-! # The simply connected covers of the inner and outer fundamental charts -/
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

namespace RealPresentation
omit [SigmaCompactSpace M] [T2Space M]
variable (P : RealPresentation G)

abbrev box (p : P.V) (r : ℝ) : Set (P.N.total P.m) := Prod.snd ⁻¹' Metric.ball p r

theorem box_local (p : P.V) (r : ℝ) : LocallyPathConnectedSpace (P.box p r) := by
  let : LocallyPathConnectedSpace P.N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  exact (Metric.isOpen_ball.preimage continuous_snd).locallyPathConnectedSpace

theorem box_simply (p : P.V) {r : ℝ} (hr : 0 < r) : SimplyConnectedSpace (P.box p r) := by
  let W := Metric.ball p r
  let : ContractibleSpace W := (convex_ball p r).contractibleSpace ⟨p,Metric.mem_ball_self hr⟩
  let e : P.box p r ≃ₜ P.N.X × W :=
    { toFun := fun z => (z.val.1,⟨z.val.2,z.property⟩)
      invFun := fun w => ⟨(w.1,w.2.val),w.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
      continuous_invFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr (SimplyConnectedSpace.prod _ _)

theorem box_stable (p : P.V) (r : ℝ) (a : P.Λ p) (z : P.N.total P.m) (hz : z ∈ P.box p r) :
    a.val • z ∈ P.box p r := by
  change (a.val • z).2 ∈ Metric.ball p r
  rw [P.base_apply]
  exact Atlas.stabilizer_ball _ a hz

@[instance_reducible] def boxAction (p : P.V) (r : ℝ) : MulAction (P.Λ p) (P.box p r) :=
  Atlas.restricted (W := P.box p r) (H := P.Λ p) (P.box_stable p r)

theorem box_mem {p : P.V} {r : ℝ} (z : P.box p r) : P.projection z.val ∈ P.chart p r := by
  rw [P.chart_image]
  exact ⟨z.val,z.property,rfl⟩

def boxMap (p : P.V) (r : ℝ) : P.box p r → P.chart p r :=
  fun z => ⟨P.projection z.val,P.box_mem z⟩

variable {P} {p : P.V} {r R : ℝ}

theorem FundamentalChart.cover_at (h : P.FundamentalChart p r) (hr : R ≤ 100*r) :
    letI := P.boxAction p R
    IsQuotientCoveringMap (P.boxMap p R) (P.Λ p) := by
  let := P.boxAction p R
  have he (x y : P.N.total P.m) (hx : x ∈ P.box p R) (hy : y ∈ P.box p R) :
      P.projection x = P.projection y ↔ ∃ a : P.Λ p, a.val • y = x :=
    h.quotient x y (Metric.ball_subset_ball hr hx) (Metric.ball_subset_ball hr hy)
  obtain ⟨q,hq,hc⟩ := Atlas.local_quotient P.quotient_map
    (Metric.isOpen_ball.preimage continuous_snd) (P.chart_image p R).symm (P.box_stable p R) he
  have eq : q = P.boxMap p R := funext fun x => Subtype.ext (hq x)
  rwa [← eq]

end RealPresentation

end Paper
end AncientKRF
end
