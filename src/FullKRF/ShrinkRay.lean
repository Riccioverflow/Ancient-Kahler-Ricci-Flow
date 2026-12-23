import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Radial potential estimate on a normalized shrinking soliton -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport
namespace AncientKRF.Paper
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem potential_on_geodesic {g : SmoothRiemannianMetric I M} {f : C^∞⟮I,M;ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    {p : M} (hp : IsMinOn (⇑f) univ p) {R : ℝ} (hR : 0 < R)
    {γ : ℝ → M} (hs : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hg : Geodesic.Equation.IsGeodesic (I := I) g γ) {t : ℝ}
    (hd : (riemannianEDistOf g p (γ t)).toReal ≤ R)
    (hv : Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) ≤ R) :
    |deriv ((⇑f) ∘ γ) t| ≤ (R + Real.sqrt (2*(Module.finrank ℝ E : ℝ))) * R ∧
      ∃ z : ℝ, HasDerivAt (deriv ((⇑f) ∘ γ)) z t ∧
        0 ≤ ricciTensor g (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) + z := by
  let v := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
  constructor
  · rw [Comparison.Hessian.deriv_comp_eq_inner_grad_velocity g f.contMDiff hs t]
    have hcs := abs_inner_le_sqrt_mul_sqrt g (γ t) (gradFun g f (γ t)) v
    refine hcs.trans (mul_le_mul ?_ hv (Real.sqrt_nonneg _) (by positivity))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hr := normalizedGradientRicciSoliton_scalar_nonneg h (γ t)
    have hpot := normalizedGradientRicciSoliton_potential_equation h (γ t)
    have hf := normalizedGradientRicciSoliton_potential_le_sq_distance_of_isMinOn h hp (γ t)
    have hsq := pow_le_pow_left₀
      (add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg (2*(Module.finrank ℝ E : ℝ))))
      (add_le_add_left hd _) 2
    linarith [sq_nonneg (R + Real.sqrt (2*(Module.finrank ℝ E : ℝ)))]
  · have hu : ContDiff ℝ 2 ((⇑f) ∘ γ) :=
      (contMDiff_iff_contDiff.mp (f.contMDiff.comp hs)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hz : deriv (deriv ((⇑f) ∘ γ)) t = hessFun g f (γ t) v v :=
      Comparison.Hessian.deriv2_comp_geo_at g f.contMDiff hs (hg t)
    refine ⟨_,(hu.differentiable_deriv_two t).hasDerivAt,?_⟩
    change 0 ≤ ricciTensor g (γ t) v v + deriv (deriv ((⇑f) ∘ γ)) t
    rw [hz, h.2.1 (γ t) v v]
    have hn : 0 ≤ g.inner (γ t) v v := by
      by_cases hv0 : v = 0
      · simp [hv0]
      exact (g.pos _ v hv0).le
    positivity

end AncientKRF.Paper
end
