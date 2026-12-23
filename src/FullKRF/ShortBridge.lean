import FullKRF.JointLog
import DifferentialGeometry.Geometry.Metric.SmoothTangentScaling
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth parametrized short homotopies contained in normal balls -/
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
omit [SigmaCompactSpace M]
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
open DifferentialGeometry.Topology.Manifold

namespace NormalData
variable {r : ℝ} (D : NormalData G r)


section
omit [T2Space M]

def bridge (t : ℝ) (p q : M) := D.exp ⟨p,Real.smoothTransition t • (D.log (p,q)).2⟩

theorem bridge_zero (p q : M) : D.bridge 0 p q = p := by
  simp only [bridge,Real.smoothTransition.zero,zero_smul,D.zero]

theorem bridge_one {p q : M} (h : q ∈ riemannianBallOf G p r) : D.bridge 1 p q = q := by
  rw [bridge,Real.smoothTransition.one,one_smul]
  exact (D.coord_spec h).2

theorem bridge_mem {p q : M} (h : q ∈ riemannianBallOf G p r) (t : ℝ) :
    D.bridge t p q ∈ riemannianBallOf G p r := by
  rw [← D.image p]
  refine ⟨Real.smoothTransition t • D.coord p q,?_,?_⟩
  · have hu : ‖D.coord p q‖ < r := by simpa using (D.coord_spec h).1
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)) hu
  · change D.exp ⟨p,D.frame p (Real.smoothTransition t • D.coord p q)⟩ = _
    rw [map_smul]
    rfl

end

variable {d : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    {f g : Y → M}

theorem bridge_smooth (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f) (hg : ContMDiff (𝓡 d) (𝓡 n) ∞ g)
    (hd : ∀ y, g y ∈ riemannianBallOf G (f y) r) :
    ContMDiff ((𝓘(ℝ)).prod (𝓡 d)) (𝓡 n) ∞ (fun p : ℝ × Y => D.bridge p.1 (f p.2) (g p.2)) := by
  have hl : ContMDiff (𝓡 d) (𝓡 n).tangent ∞ (fun y => D.log (f y,g y)) :=
    fun y => (D.smooth_log _ _ (hd y)).comp y (hf.prodMk hg y)
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.smoothTransition :=
    contMDiff_iff_contDiff.mpr Real.smoothTransition.contDiff
  exact D.smooth.comp (contMDiff_tangent_scaling.comp (ht.prodMap hl))

end NormalData
end ShortArc

end Paper
end AncientKRF
end
