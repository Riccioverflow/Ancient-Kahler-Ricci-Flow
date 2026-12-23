import FullKRF.ModelCurvature
import FullKRF.ModelRadius

/-! # Uniform normal balls on the entire normalized Kähler model class -/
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

namespace ShortArc
variable {m : ℕ}

theorem normal_models (m : ℕ) (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ (d : ℕ) (Y : Type u) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
        [IsManifold (𝓡 d) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
        (H : SmoothRiemannianMetric (𝓡 d) Y) (L : TangentJ (𝓡 d) Y),
        InKahlerModels H L m κ → Nonempty (NormalData H r) := by
  by_cases hm : m = 0
  · refine ⟨1,one_pos,le_rfl,?_⟩
    intro d Y _ _ _ _ _ H L h
    obtain ⟨_,_,_,_,_,⟨P⟩⟩ := h
    have := P.lt
    omega
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2*m)))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨r,hr,hr',h⟩ := bounded_models.{u} (n := 2*m) (m := m) hκ
    (show 0 < 2 * ((↑(2*m : ℕ) : ℝ))^2 by positivity)
  refine ⟨r,hr,hr',?_⟩
  intro d Y _ _ _ _ _ H L hm'
  have hd : d = 2*m := by
    obtain ⟨_,_,_,_,_,⟨P⟩⟩ := hm'
    exact P.dim
  subst d
  exact h Y H L hm' hm'.bound

end ShortArc

end Paper
end AncientKRF
end
