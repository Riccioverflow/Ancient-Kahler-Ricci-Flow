import KRFRank.NullParallel
import KRFRank.OrderParallel
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv

/-! # Endpoint isometries preserving the zero bisections -/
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


structure NullIsometry (g : SmoothRiemannianMetric I M) (J : TangentJ I M) {x y : M}
    (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y) : Prop where
  inner : ∀ u v, g.inner y (A u) (A v) = g.inner x u v
  complex : ∀ u, A (J x u) = J y (A u)
  null : ∀ u v, bisec (paperRm g y) (J y) (A u) (A v) = 0 ↔
    bisec (paperRm g x) (J x) u v = 0

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem stationary_endpoint (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (W : ∀ t, TangentSpace I (γ t)) (hw : ∀ t ∈ Icc 0 b, Stationary g γ W t) :
    W b = parallelTransportLinearEquivOnIcc g γ (hγ.of_le (by decide)) hb (W 0) := by
  let h₂ : ContMDiff Iᵣ I (2 : ℕ∞) γ := hγ.of_le (by decide)
  let Z := parallelTransportSectionOnIcc g γ h₂ hb (W 0)
  exact parallel_transport_unique_of_eq_at_point g γ (N := 2) le_rfl h₂
    W Z (fun t ht => (hw t ht).1)
    (fun _ ht => parallelTransportSectionOnIcc_differentiableAt g γ h₂ hb _ ht)
    (fun t ht => (hw t ht).2)
    (fun _ ht => parallelTransportSectionOnIcc_covDerivAlong g γ h₂ hb _ ht)
    (left_mem_Icc.mpr hb.le) (parallelTransportSectionOnIcc_initial g γ h₂ hb _).symm
    b ⟨hb.le,le_rfl⟩

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.isometry [CompactSpace M] (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b) :
    NullIsometry g J (x := γ 0) (y := γ b)
      (parallelTransportLinearEquivOnIcc g γ (hγ.of_le (by decide)) hb) := by
  refine ⟨parallelTransportLinearEquivOnIcc_inner g γ _ hb,?_,?_⟩
  · intro u
    obtain ⟨U,hu,hU,hj⟩ := transport_line_on hk hγ hb u
    have he := stationary_endpoint hγ hb U hU
    have hf := stationary_endpoint hγ hb _ hj
    rw [hu] at he
    rw [hu] at hf
    rw [← he,← hf]
  intro u v
  obtain ⟨U,hu,hU,_⟩ := transport_line_on hk hγ hb u
  obtain ⟨V,hv,hV,_⟩ := transport_line_on hk hγ hb v
  rw [← hu,← hv,← stationary_endpoint hγ hb U hU,← stationary_endpoint hγ hb V hV]
  exact h.transport hk hγ hb hU hV b ⟨hb.le,le_rfl⟩


end AncientKRF.TwoPlanes
end
