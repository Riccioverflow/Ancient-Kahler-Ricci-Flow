import KRFRank.RadialPath
import KRFRank.MaxProjectionTransport

/-! # Constant radial components of the projection onto the maximizing span -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [T2Space (TangentBundle I M)]

omit [T2Space M] [BoundarylessManifold I M] in
theorem nearby_radial_paths (g : SmoothRiemannianMetric I M) (p : M) :
    ∀ᶠ y in 𝓝 p, ∃ γ : ℝ → M, ContMDiff Iᵣ I ∞ γ ∧ γ 0 = p ∧ γ 1 = y ∧
      ∀ v, ∀ t, Stationary g γ (fun s => radialTransportSection g p v (γ s)) t := by
  let e := normalChartAt g p
  have hp := normalChartAt_source g p
  have ec : ContinuousAt e p := e.contMDiffOn_toFun.continuousOn.continuousAt
    (e.open_source.mem_nhds hp)
  have hc : ContinuousAt (fun y => ‖(2:ℝ) • e y‖) p := (continuousAt_const.smul ec).norm
  have hn : ∀ᶠ y in 𝓝 p, ‖(2:ℝ) • e y‖ < Geodesic.radialRadius g p :=
    hc.eventually (gt_mem_nhds (by
      change ‖(2:ℝ) • e p‖ < _
      rw [show e p = 0 from normalChartAt_centre g p,smul_zero,norm_zero]
      exact Geodesic.radialRadius_pos g p))
  filter_upwards [e.open_source.mem_nhds hp,hn] with y hy ny
  obtain ⟨γ,hγ,h₀,h₁,hs⟩ := radial_path g p ((2:ℝ) • e y) ny
  refine ⟨γ,hγ,h₀,h₁.trans ?_,hs⟩
  have he : (1/2:ℝ) • (2:ℝ) • e y = e y := by rw [smul_smul]; norm_num
  apply (congrArg (fun v : E => expMap g p (show TangentSpace I p from v)) he).trans
  exact (normalChartAt_symm_apply g p (e.map_source hy)).symm.trans (e.left_inv hy)

variable [CompactSpace M] [ConnectedSpace M]

theorem MaxFamily.radial_frame (h : MaxFamily g J c) (p : M)
    (e : Module.Basis (Fin Rk) ℝ (TangentSpace I p))
    (ho : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) :
    ∃ X : Fin Rk → SmoothField I M, ∀ᶠ y in 𝓝 p, ∀ i j,
      g.inner y (X i y) (X j y) = (if i = j then 1 else 0) ∧
      g.inner y (maxProjection g J c y (X i y)) (X j y) =
        g.inner p (maxProjection g J c p (e i)) (e j) := by
  obtain ⟨_,X,_,_,he⟩ := exists_localized_radial_transport_sections g p e
  refine ⟨X,?_⟩
  filter_upwards [he,nearby_radial_paths g p] with y hy hγ
  obtain ⟨γ,hγ,h₀,h₁,hs⟩ := hγ
  have hz (a) : radialTransportSection g p a p = a :=
    radialTransportSection_center g p a 0
      (by change ‖(0:E)‖ < _; rw [norm_zero]; exact Geodesic.radialRadius_pos g p)
  intro i j
  have hV (a) : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ
      (fun s => radialTransportSection g p a (γ s)) t := fun t _ => hs a t
  let f (z : M) := g.inner z (maxProjection g J c z (radialTransportSection g p (e i) z))
    (radialTransportSection g p (e j) z)
  let l (z : M) := g.inner z (radialTransportSection g p (e i) z) (radialTransportSection g p (e j) z)
  have hh : f (γ 1) = f (γ 0) := h.projection_along hγ zero_lt_one (hV (e i)) (hV (e j))
  have hk : l (γ 1) = l (γ 0) := Stationary.inner_const hγ (hV (e i)) (hV (e j)) 1 ⟨zero_le_one,le_rfl⟩
  rw [h₀,h₁] at hh hk
  unfold f at hh
  unfold l at hk
  rw [hz,hz] at hh hk
  rw [ho] at hk
  rw [hy i,hy j]
  exact ⟨hk,hh⟩

end AncientKRF.TwoPlanes
end
