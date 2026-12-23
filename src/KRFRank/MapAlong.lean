import KRFRank.FixedChain

/-! # Second fundamental form along an arbitrary section of a curve -/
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
open Connection.ParallelTransport.AlongCurve
open Connection.ParallelTransport.Derivative
open Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Parallel
variable {i : M → M} {c : ℝ → M} {u v : TangentSpace 𝓘(ℝ,E) x}
local notation "Vx" => (TangentSpace I₁ : M → Type _)
local notation "Dc" => fun t : ℝ => mfderiv Iᵣ I₁ c t (1:ℝ)

theorem map_along (g : SmoothRiemannianMetric I₁ M) (hi : ContMDiff I₁ I₁ ∞ i)
    (hc' : ContMDiff Iᵣ I₁ ∞ c)
    (V : ∀ s, Vx (c s)) (t : ℝ)
    (hv : ContMDiffAt Iᵣ (I₁).tangent ∞ (fun s => (⟨c s,V s⟩ : TangentBundle I₁ M)) t) :
    covDerivAlong g (i ∘ c) (fun s => mfderiv I₁ I₁ i (c s) (V s)) t =
      mfderiv I₁ I₁ i (c t) (covDerivAlong g c V t) +
      secondFundamentalFormAmbientAt g g i (c t) (Dc t) (V t) := by
  let x := c t
  let z := chartCurve (I := I₁) x c
  let q := chartCurve (I := I₁) (i x) (i ∘ c)
  let F := writtenInExtChartAt I₁ I₁ x i
  let X := chartRepAt (I := I₁) c V t
  let W := fun s => mfderiv I₁ I₁ i (c s) (V s)
  let D := tangentLinearMapToModel (mfderiv I₁ I₁ i x)
  obtain ⟨hc,hX⟩ := (contMDiffAt_tangentField_iff (V := V)).mp hv
  have hz : ContDiffAt ℝ ∞ z t :=
    ((contMDiffAt_extChartAt' (mem_chart_source E x)).comp t hc).contDiffAt
  have hF : ContDiffAt ℝ ∞ F (z t) := by
    have he := (contMDiffAt_iff.mp (hi x)).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ,contDiffWithinAt_univ] at he
    exact he
  have hn : ∀ᶠ s in 𝓝 t, c s ∈ chartLeviCivitaGoodSet (I := I₁) x := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source x))
  have hq : q =ᶠ[𝓝 t] F ∘ z := by
    filter_upwards [hn] with s hs
    dsimp only [q,z,F,chartCurve,writtenInExtChartAt,Function.comp_apply]
    rw [(extChartAt I₁ x).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hs)]
  have he : chartRepAt (I := I₁) (i ∘ c) W t =ᶠ[𝓝 t]
      fun s => fderiv ℝ F (z s) (X s) := by
    filter_upwards [hn,((hi x).continuousAt.comp hc.continuousAt).preimage_mem_nhds
      ((chartAt E (i x)).open_source.mem_nhds (mem_chart_source E (i x)))] with s hs hu
    have eq := trivToE_mfderiv_trivFromE x (c s) (i x)
      (chartLeviCivitaGoodSet_mem_chartAt_source hs) hu (hi.mdifferentiable (by decide) (c s))
      (trivToE I₁ x (c s) (V s))
    rw [from_to hs] at eq
    exact eq
  have hD : fderiv ℝ F (z t) = D := by
    ext v
    exact (tangentLinearMapToModel_mfderiv_eq_fderiv_writtenInExtChartAt
      (hi.mdifferentiable (by decide) x) v).symm
  have hh := (hz.differentiableAt (by simp)).hasDerivAt
  have hq' := ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hh).deriv
  have hL := ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hw : deriv (fun s => fderiv ℝ F (z s) (X s)) t =
      fderiv ℝ (fderiv ℝ F) (z t) (deriv z t) (X t) + fderiv ℝ F (z t) (deriv X t) :=
    ((hL.comp_hasDerivAt t hh).clm_apply (hX.differentiableAt (by simp)).hasDerivAt).deriv
  have hu : deriv z t = (Dc t : E) := by
    have he := chartCoord_mfderiv_along_curve_eq_fderiv
      (I := I₁) (M := M) (γ := c) hc' (c t) (mem_chart_source E (c t))
    change deriv ((extChartAt I₁ (c t)) ∘ c) t = _
    rw [← fderiv_apply_one_eq_deriv]
    exact he.symm.trans ((trivToE_basepoint (c t) (Dc t)).trans
      (tangentSpaceModelContinuousLinearEquiv_apply (c t) _))
  have hv' : X t = (V t : E) :=
    (trivToE_basepoint (c t) (V t)).trans (tangentSpaceModelContinuousLinearEquiv_apply (c t) _)
  rw [cov_along_chart,cov_along_chart]
  change deriv (chartRepAt (i ∘ c) W t) t + chartChristoffelContraction g (i x)
    (deriv q t) (chartRepAt (i ∘ c) W t t) (q t) =
    D (deriv X t + chartChristoffelContraction g x (deriv z t) (X t) (z t)) +
      secondFundamentalFormModelValue g g i x (Dc t) (V t)
  rw [he.deriv_eq,he.eq_of_nhds,hq.deriv_eq,hq',hw,hD,map_add,← hu,← hv']
  change _ = _ + (fderiv ℝ (fderiv ℝ F) (z t) (deriv z t) (X t) +
    chartChristoffelContraction g (i x) (D (deriv z t)) (D (X t)) (q t) -
    D (chartChristoffelContraction g x (deriv z t) (X t) (z t)))
  abel


end AncientKRF.Soliton
end
