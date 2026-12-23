import KRFRank.FieldFlow
import KRFRank.FixedCommutator
import DifferentialGeometry.Geometry.Bundle.Tangent.SmoothSectionExtension
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet

/-! # Realizing two directions by a smooth surface through a point -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E




open Rectangles
variable {y : fixedComponent A p} {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)
local notation "Ik" => 𝓘(ℝ,Vk)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {b : SmoothRiemannianMetric (𝓡 k) N} {i : N → M}

open Connection.ParallelTransport.AlongCurve
open Connection.ParallelTransport.Derivative
open Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Parallel

open Variation Variation.Covariant Variation.Covariant.TwoParameterFields
open Function
local notation "I₂" => ModelWithCorners.prod Iᵣ Iᵣ
variable [T2Space N] [T2Space M]


open Sphere.Dolbeault

theorem surface_directions [CompactSpace N] (z : N) (u v : TangentSpace Ik z) :
    ∃ U : ℝ → ℝ → N, ContMDiff I₂ Ik ∞ (uncurry U) ∧ U 0 0 = z ∧
      varFst (I := Ik) U 0 0 = u ∧ varSnd (I := Ik) U 0 0 = v := by
  obtain ⟨X,hX,hx⟩ := exists_contMDiff_tangentField_eq (I := Ik) z u
  let Y : SmoothField Ik N := ⟨X,hX⟩
  obtain ⟨c,hc,_,hz,hv⟩ := Variation.Curve.exists_smooth_curve (I := Ik)
    z v univ isOpen_univ (mem_univ z)
  let U := fun s t => fieldFlow Y s (c t)
  have he : U 0 = c := by unfold U; rw [fieldFlow_zero]; rfl
  refine ⟨U,(fieldFlow_regular Y).comp (contMDiff_fst.prodMk (hc.comp contMDiff_snd)),
    (congrFun he 0).trans hz,?_,?_⟩
  · change mfderiv Iᵣ Ik (fun s => fieldFlow Y s (c 0)) 0 (1 : ℝ) = u
    rw [fieldFlow_velocity,fieldFlow_zero,id_eq,hz]
    exact hx
  change mfderiv Iᵣ Ik (U 0) 0 (1 : ℝ) = v
  rw [he]
  exact hv

end AncientKRF.Soliton
end
