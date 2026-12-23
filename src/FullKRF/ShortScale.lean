import KRFRadius.Normal
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.UniformLocalVolume

/-! # A uniform scale for normal coordinates under a fixed curvature bound -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
namespace ShortArc
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open MeasureTheory
attribute [local instance] Radius.measurableE Radius.borelE
variable {K : ℝ}

theorem ratio_radius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (hκ : 0 < κ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ r < s ∧ Radius.Ratio E r κ s := by
  let v := κ*s^(Module.finrank ℝ E)
  have hv : 0 < v := by unfold v; positivity
  let D := cgtVolumeInjRadius E 0 (8*s) v
  have hD : 0 < D := cgtVolumeInjRadius_pos le_rfl (by positivity) hv
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hs hD)
  refine ⟨r,hr,lt_min_iff.mp hr' |>.1,?_⟩
  have hm : r < D := (lt_min_iff.mp hr').2
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hD).mpr hm) ?_
  have h := ofReal_cgtVolumeInjRadius_le (E := E) (v := v)
    (q := 0) le_rfl (R := 8*s) (by positivity)
  rw [show 8*s/16 = s/2 by ring,show 8*s/8 = s by ring,show 8*s/4 = s+s by ring] at h
  unfold v at h
  rw [ENNReal.ofReal_mul hκ.le,ENNReal.ofReal_pow hs.le] at h
  exact h

theorem scales (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (hκ : 0 < κ) (hk : 0 < K) :
    ∃ s r : ℝ, 0 < r ∧ r < s ∧ s ≤ 1 ∧ Radius.Ratio E r κ s ∧
      8*s ≤ Real.pi / Real.sqrt K ∧ Radius.Small (Module.finrank ℝ E) s K := by
  obtain ⟨R,hR,hR',h⟩ := Jacobi.exists_uniform_intrinsicFrame_gronwall_scale
    (Module.finrank ℝ E) (show 0 < min 1 (Real.pi / Real.sqrt K) by positivity) hk.le
  obtain ⟨r,hr,hr',hrat⟩ := ratio_radius E hκ (show 0 < R/8 by positivity)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hR'
  exact ⟨R/8,r,hr,hr',by linarith,hrat,by linarith,fun a ha ha' => h a ha (by linarith)⟩

end ShortArc

end Paper
end AncientKRF
end
