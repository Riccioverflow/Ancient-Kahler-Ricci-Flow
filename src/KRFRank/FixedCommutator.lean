import KRFRank.FixedChain
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.Jets

/-! # Curvature naturality along a smooth two-parameter family in the component -/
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


theorem FixedInclusion.var_curvature (h : FixedInclusion g A b i)
    (U : ℝ → ℝ → N) (hu : ContMDiff I₂ Ik ∞ (uncurry U))
    (V : ∀ s t : ℝ, TangentSpace Ik (U s t))
    (hv : ContMDiff I₂ (Ik).tangent ∞
      (fun q : ℝ × ℝ => (⟨U q.1 q.2,V q.1 q.2⟩ : TangentBundle Ik N))) (s t : ℝ) :
    varCurv g (fun r a => i (U r a)) (fun r a => mfderiv Ik I₁ i (U r a) (V r a)) s t =
      mfderiv Ik I₁ i (U s t) (varCurv b U V s t) := by
  let F := fun r a => i (U r a)
  let P := fun (W : ∀ r a : ℝ, TangentSpace Ik (U r a)) =>
    fun r a => mfderiv Ik I₁ i (U r a) (W r a)
  have HF (W : ∀ r a : ℝ, TangentSpace Ik (U r a)) (hw : ContMDiff I₂ (Ik).tangent ∞
      (fun q : ℝ × ℝ => (⟨U q.1 q.2,W q.1 q.2⟩ : TangentBundle Ik N))) :
      covFst g F (P W) = P (covFst b U W) := by
    funext r a
    exact h.along (c := fun y => U y a) (fun y => W y a) r
      ((hw.comp (contMDiff_id.prodMk (contMDiff_const (c := a)))) r)
  have HS (W : ∀ r a : ℝ, TangentSpace Ik (U r a)) (hw : ContMDiff I₂ (Ik).tangent ∞
      (fun q : ℝ × ℝ => (⟨U q.1 q.2,W q.1 q.2⟩ : TangentBundle Ik N))) :
      covSnd g F (P W) = P (covSnd b U W) := by
    funext r a
    exact h.along (c := U r) (W r) a
      ((hw.comp ((contMDiff_const (c := r)).prodMk contMDiff_id)) a)
  have h₁ : Coordinates.IsSmoothVariation (I := Ik) U := hu.of_le (by decide)
  have h₂ : Coordinates.IsSmoothVariation (I := I₁) F := (h.regular.comp hu).of_le (by decide)
  have ha := cov_commute_global g F h₂ (P V)
    ((h.regular.contMDiff_tangentMap (m := ∞) (by simp)).comp hv) s t
  change covFst g F (covSnd g F (P V)) s t - covSnd g F (covFst g F (P V)) s t =
    varCurv g F (P V) s t at ha
  rw [HS V hv,HF V hv,HF _ (cov_snd_smooth b U V hv),HS _ (cov_fst_smooth b U V hv)] at ha
  rw [← cov_commute_global b U h₁ V hv s t,map_sub]
  exact ha.symm

end AncientKRF.Soliton
end
