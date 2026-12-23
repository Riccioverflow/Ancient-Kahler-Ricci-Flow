import FullKRF.Obstruction

/-! # Global curvature bounds from the original ancient Kähler hypotheses -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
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
variable [ConnectedSpace M]

theorem KahlerData.past_bounds (h : KahlerData F J κ) : PastBounds F := by
  by_cases hn : n = 0
  · intro b hb
    refine ⟨0,le_rfl,fun t ht x => ?_⟩
    have hh := (AncientFlow.curvature h.kahler h.bk (ht.trans hb.le) x).2
    simpa only [finrank_euclideanSpace_fin,hn,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,zero_mul] using hh
  let : NeZero n := ⟨hn⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  by_contra hp
  obtain ⟨B⟩ := h.blowups hp
  obtain ⟨c⟩ := B.extract
  exact c.impossible

/-- This argument works in both the compact and the noncompact case. -/
theorem KahlerData.uniform (h : KahlerData F J κ) : F.UniformCurvature :=
  h.uniform_of_past h.past_bounds

theorem KahlerData.solution (h : KahlerData F J κ) : F.KappaSolution J κ :=
  ⟨h.kahler,h.bk,h.uniform,h.nc⟩

end Paper
end AncientKRF
end
