import FullKRF.ModelAffine
import FullKRF.NormalBounds

/-! # Uniform normal balls for normalized models with a curvature bound -/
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
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))] {K r : ℝ}


variable {m : ℕ}

theorem bounded_models (hκ : 0 < κ) (hk : 0 < K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
        [IsManifold (𝓡 n) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
        (H : SmoothRiemannianMetric (𝓡 n) Y) (L : TangentJ (𝓡 n) Y),
        InKahlerModels H L m κ → (∀ y, rmNorm H y ≤ K) → Nonempty (NormalData H r) := by
  obtain ⟨s,r,hr,hs,hs₁,ratio,hpi,he⟩ := scales 𝔼 hκ hk
  refine ⟨r,hr,hs.le.trans hs₁,?_⟩
  intro Y _ _ _ _ _ H L h hb
  let : ConnectedSpace Y := h.connected
  let : IsManifold (𝓡 n) 1 Y := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) Y) := inferInstance
  have hc := h.ricci
  obtain ⟨hn,F,rfl,_,nc,_⟩ := h
  refine from_bounds (F.complete 0 le_rfl) hb hc ?_ hr hs ratio hk hpi he
  intro x
  apply (nc 0 le_rfl).2 x s (hr.trans hs)
  intro y _
  rw [hn,le_div_iff₀ (sq_pos_of_pos (hr.trans hs)),one_mul]
  exact pow_le_one₀ (hr.trans hs).le hs₁

end ShortArc

end Paper
end AncientKRF
end
