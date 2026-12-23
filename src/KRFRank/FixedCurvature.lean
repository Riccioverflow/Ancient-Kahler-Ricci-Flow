import KRFRank.FixedVariation
import KRFRank.KahlerOperator
import KRFRank.BlockIsometry
import KRFRank.FixedKahler

/-! # Restriction of the curvature tensor and positivity of bisectional curvature -/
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


variable [CompactSpace N]

theorem FixedInclusion.curvature (h : FixedInclusion g A b i)
    (z : N) (u v w : TangentSpace Ik z) :
    mfderiv Ik I₁ i z (riemannOp (metricCov b) z u v w) =
      riemannOp (metricCov g) (i z) (mfderiv Ik I₁ i z u) (mfderiv Ik I₁ i z v)
        (mfderiv Ik I₁ i z w) := by
  obtain ⟨U,hu,hz,h₁,h₂⟩ := surface_directions z u v
  subst z
  obtain ⟨X,hX,hx⟩ := exists_contMDiff_tangentField_eq (I := Ik) (U 0 0) w
  have he := h.var_curvature U hu (fun r a => X (U r a)) (hX.comp hu) 0 0
  have ha : ContMDiff Iᵣ Ik ∞ (fun s => U s 0) := hu.comp (contMDiff_id.prodMk contMDiff_const)
  have hb : ContMDiff Iᵣ Ik ∞ (U 0) := hu.comp (contMDiff_const.prodMk contMDiff_id)
  change riemannOp (metricCov g) (i (U 0 0))
      (mfderiv Iᵣ I₁ (i ∘ fun s => U s 0) 0 (1 : ℝ))
      (mfderiv Iᵣ I₁ (i ∘ U 0) 0 (1 : ℝ)) (mfderiv Ik I₁ i (U 0 0) (X (U 0 0))) =
    mfderiv Ik I₁ i (U 0 0) (riemannOp (metricCov b) (U 0 0)
      (varFst (I := Ik) U 0 0) (varSnd (I := Ik) U 0 0) (X (U 0 0))) at he
  rw [mfderiv_comp_apply 0 (h.regular.mdifferentiableAt (by decide))
    (ha.mdifferentiableAt (by decide)),
    mfderiv_comp_apply 0 (h.regular.mdifferentiableAt (by decide))
    (hb.mdifferentiableAt (by decide)),hx,h₁,h₂] at he
  unfold varFst at h₁
  unfold varSnd at h₂
  erw [h₁,h₂] at he
  exact he.symm

theorem FixedInclusion.rm (h : FixedInclusion g A b i)
    (z : N) (u v w a : TangentSpace Ik z) :
    paperRm b z u v w a = paperRm g (i z) (mfderiv Ik I₁ i z u) (mfderiv Ik I₁ i z v)
      (mfderiv Ik I₁ i z w) (mfderiv Ik I₁ i z a) := by
  apply neg_injective
  rw [← inner_operator,h.metric,h.curvature,inner_operator]

theorem FixedInclusion.positive (h : FixedInclusion g A b i) {K : TangentJ Ik N}
    (hh : Intertwines J i K) (hp : StrictBK g J) : StrictBK b K := by
  intro z u v hu hv
  rw [bisec,h.rm,hh,hh]
  exact hp (i z) _ _ (fun he => hu (h.inj z (he.trans (map_zero _).symm)))
    (fun he => hv (h.inj z (he.trans (map_zero _).symm)))

end AncientKRF.Soliton
end
