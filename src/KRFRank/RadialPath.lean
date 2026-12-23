import KRFRank.TransportedSlots
import KRFFlat.Local

/-! # Smooth curves realizing all nearby radial transports -/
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
theorem radial_path (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (hu : ‖u‖ < Geodesic.radialRadius g p) :
    ∃ γ : ℝ → M, ContMDiff Iᵣ I ∞ γ ∧ γ 0 = p ∧ γ 1 = expMap g p (show TangentSpace I p from (1/2:ℝ) • u) ∧
      ∀ v, ∀ t, Stationary g γ (fun s => radialTransportSection g p v (γ s)) t := by
  let φ := fun t : ℝ => t/(1+t^2)
  have hφ (t) : φ t ∈ Ioo (-1:ℝ) 1 := by
    unfold φ
    rw [mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [sq_nonneg (t-1/2),sq_nonneg (t+1/2)]
  have hd : ContDiff ℝ ∞ φ := contDiff_id.div
    (contDiff_const.add (contDiff_id.pow 2)) (fun t => by change (1:ℝ)+t^2 ≠ 0; positivity)
  let δ := fun t : ℝ => expMap g p (show TangentSpace I p from t • u)
  have hs (t : ℝ) : ContMDiffAt Iᵣ I ∞ δ (φ t) := by
    have hc : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ (fun s : ℝ => s • (u : E)) :=
      contMDiff_id.smul contMDiff_const
    have hn := Geodesic.norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p (v := (show TangentSpace I p from u)) hu
      (s := φ t) ⟨(hφ t).1.le,by linarith [(hφ t).2]⟩
    exact (GaussLemma.expMap_contMDiffAt_infty_of_norm_lt_radius g p hn).comp (φ t) hc.contMDiffAt
  refine ⟨fun t => δ (φ t),fun t => (hs t).comp t hd.contMDiff.contMDiffAt,?_,?_,?_⟩
  · change δ (φ 0) = p
    rw [show φ 0 = 0 by simp [φ]]
    unfold δ
    rw [zero_smul]
    exact expMap_zero g p
  · exact congrArg δ (show φ 1 = 1/2 by norm_num [φ])
  intro v t
  let V := radialParallelTransportSection g p (v := u) hu v
  have he : (fun s => radialTransportSection g p v (δ (φ s))) = fun s => V (φ s) :=
    funext fun s => radialTransportSection_pullback_eq g p v (X := u) hu (hφ s)
  rw [he]
  have ht : φ t ∈ Ioo (-1:ℝ) 2 := ⟨(hφ t).1,by linarith [(hφ t).2]⟩
  have hV := radialParallelTransportSection_differentiableAt g p (v := u) hu v ht
  have hf := hd.differentiable (by simp) t
  refine ⟨hV.comp t hf,?_⟩
  rw [covDerivAlong_comp g δ V φ t ((hs t).mdifferentiableAt (by simp)) hV hf]
  exact (congrArg (deriv φ t • ·) (radialParallelTransportSection_covDerivAlong g p (v := u) hu v ht)).trans
    (smul_zero _)


end AncientKRF.TwoPlanes
end
