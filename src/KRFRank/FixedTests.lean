import KRFRank.ReturnSign
import KRFRank.FixedMinimum

/-! # Tests for a local minimum and a regular point in a fixed component -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]



variable [ConnectedSpace M] {y : fixedComponent (action h.kahler f t) p}

theorem StrictShrinker.regular_fixed (h : StrictShrinker G J f)
    {y : fixedComponent (action h.kahler f t) p} (hn : σ ≠ 0)
    (hy : gradFun G f y.val ≠ 0) :
    DescendingAt (fun z : fixedComponent (action h.kahler f t) p => σ * f z.val) y := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  obtain ⟨e,he,hi⟩ := radial_injective hc y.val
  let A := action h.kahler f t
  let W := fixedModel A y.val
  have ha : Preserves G A := action_isometry h.kahler h.soliton _
  let : LocallyPathConnectedSpace (fixedComponent A p) := locally_path_fixed hc ha p
  let F := signed σ f
  have hret : (gradFun G F y.val : Eu) ∈ W := by
    rw [signed_grad]
    exact W.smul_mem σ (grad_return h.soliton (fixed_apply y.property))
  let w : W := ⟨gradFun G F y.val,hret⟩
  refine regular_descent (e := he.liftFixed (y := y) ha) (v := -w)
    (F.contMDiff.continuous.comp continuous_subtype_val) (he.lift_center ha)
    (he.lift_images ha hi) (he.lift_cont ha) (he.fixed_two F W) ?_
  change fderiv ℝ (fun u : W => F (e u)) 0 (-w) < 0
  rw [map_neg,he.fixed_first]
  exact neg_neg_of_pos (G.pos y.val _ (show gradFun G F y.val ≠ 0 by
    rw [signed_grad]; exact smul_ne_zero hn hy))

theorem ReturnSign.fixed_local_min (hw : ReturnSign G y.val t σ)
    (hn : σ ≠ 0) (hy : gradFun G f y.val = 0) :
    IsLocalMin (fun z : fixedComponent (action h.kahler f t) p => σ * f z.val) y := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  obtain ⟨e,he,hi⟩ := radial_injective hc y.val
  obtain ⟨P,hP,hz,hpos⟩ := hw.projector h.kahler h.positive h.soliton hn hy
  exact he.fixed_minimum hi h.soliton hy hP hz hpos



end Soliton
end AncientKRF
end
