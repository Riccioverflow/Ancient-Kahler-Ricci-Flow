import KRFRank.FixedDefect
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionAtBasepoint
import KRFCover.Rotate

/-! # The derivative of the immersion commutes with covariant differentiation along curves -/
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


theorem cov_along_chart (g : SmoothRiemannianMetric I₁ M) (c : ℝ → M)
    (V : ∀ s, TangentSpace I₁ (c s)) (t : ℝ) :
    (covDerivAlong g c V t : E) = chartCovDerivAlong g (c t) c (chartRepAt c V t) t := by
  have he := covDerivAlong_chartCoord g c V t
  exact ((trivToE_basepoint (c t) (covDerivAlong g c V t)).trans
    (tangentSpaceModelContinuousLinearEquiv_apply (c t) _)).symm.trans he

theorem FixedInclusion.along (h : FixedInclusion g A b i) {c : ℝ → N}
    (V : ∀ s, TangentSpace Ik (c s)) (t : ℝ)
    (hv : ContMDiffAt Iᵣ (Ik).tangent ∞ (fun s => (⟨c s,V s⟩ : TangentBundle Ik N)) t) :
    covDerivAlong g (i ∘ c) (fun s => mfderiv Ik I₁ i (c s) (V s)) t =
      mfderiv Ik I₁ i (c t) (covDerivAlong b c V t) := by
  let x := c t
  let z := chartCurve (I := Ik) x c
  let q := chartCurve (I := I₁) (i x) (i ∘ c)
  let F := writtenInExtChartAt Ik I₁ x i
  let X := chartRepAt (I := Ik) c V t
  let W := fun s => mfderiv Ik I₁ i (c s) (V s)
  let D := tangentLinearMapToModel (mfderiv Ik I₁ i x)
  obtain ⟨hc,hX⟩ := (contMDiffAt_tangentField_iff (V := V)).mp hv
  have hz : ContDiffAt ℝ ∞ z t :=
    ((contMDiffAt_extChartAt' (mem_chart_source Vk x)).comp t hc).contDiffAt
  have hF : ContDiffAt ℝ ∞ F (z t) := by
    have he := (contMDiffAt_iff.mp (h.regular x)).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ,contDiffWithinAt_univ] at he
    exact he
  have hn : ∀ᶠ s in 𝓝 t, c s ∈ chartLeviCivitaGoodSet (I := Ik) x := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source x))
  have hq : q =ᶠ[𝓝 t] F ∘ z := by
    filter_upwards [hn] with s hs
    dsimp only [q,z,F,chartCurve,writtenInExtChartAt,Function.comp_apply]
    rw [(extChartAt Ik x).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hs)]
  have he : chartRepAt (I := I₁) (i ∘ c) W t =ᶠ[𝓝 t]
      fun s => fderiv ℝ F (z s) (X s) := by
    filter_upwards [hn,((h.regular x).continuousAt.comp hc.continuousAt).preimage_mem_nhds
      ((chartAt E (i x)).open_source.mem_nhds (mem_chart_source E (i x)))] with s hs hu
    have eq := trivToE_mfderiv_trivFromE x (c s) (i x)
      (chartLeviCivitaGoodSet_mem_chartAt_source hs) hu (h.regular.mdifferentiable (by decide) (c s))
      (trivToE Ik x (c s) (V s))
    rw [from_to hs] at eq
    exact eq
  have hD : fderiv ℝ F (z t) = D := by
    ext v
    exact (tangentLinearMapToModel_mfderiv_eq_fderiv_writtenInExtChartAt
      (h.regular.mdifferentiable (by decide) x) v).symm
  have hh := (hz.differentiableAt (by simp)).hasDerivAt
  have hq' := ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hh).deriv
  have hL := ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hw : deriv (fun s => fderiv ℝ F (z s) (X s)) t =
      fderiv ℝ (fderiv ℝ F) (z t) (deriv z t) (X t) + fderiv ℝ F (z t) (deriv X t) :=
    ((hL.comp_hasDerivAt t hh).clm_apply (hX.differentiableAt (by simp)).hasDerivAt).deriv
  have hzero : secondFundamentalFormModelValue b g i x (deriv z t) (X t) = 0 :=
    h.zero_defect x (deriv z t) (X t)
  have hb := sub_eq_zero.mp hzero
  rw [cov_along_chart,cov_along_chart]
  change deriv (chartRepAt (i ∘ c) W t) t + chartChristoffelContraction g (i x)
    (deriv q t) (chartRepAt (i ∘ c) W t t) (q t) =
    D (deriv X t + chartChristoffelContraction b x (deriv z t) (X t) (z t))
  rw [he.deriv_eq,he.eq_of_nhds,hq.deriv_eq,hq',hw,hD,map_add,add_right_comm]
  exact congrArg (fun a => a + D (deriv X t)) hb |>.trans (add_comm _ _)

end AncientKRF.Soliton
end
