import FullKRF.HomotopyIntegral
import DifferentialGeometry.Geometry.Bundle.Section

/-! # Smooth extension of a linear family of tangent vectors at a point -/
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


theorem extend_frame (p : M) (L : 𝔼 →ₗ[ℝ] TangentSpace (𝓡 n) p) :
    ∃ V : ∀ z : M × 𝔼, TangentSpace (𝓡 n) z.1,
      ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n).tangent ∞
        (fun z => (⟨z.1,V z⟩ : TangentBundle (𝓡 n) M)) ∧ ∀ u, V (p,u) = L u := by
  let b := Module.finBasis ℝ 𝔼
  choose X hX using fun i => ContMDiffSection.exists_eq_at (I := 𝓡 n)
    (F := 𝔼) (V := (TangentSpace (𝓡 n) : M → Type _))
    (n := (⊤ : ℕ∞)) p (L (b i))
  let U := fun i (z : M × 𝔼) => b.coord i z.2 • X i z.1
  refine ⟨fun z => ∑ i, U i z,?_,?_⟩
  · have hb : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (fun z : M × 𝔼 => z.1) := contMDiff_fst
    apply hb.sum_bundle (F := 𝔼) (V := (TangentSpace (𝓡 n) : M → Type _))
      (u := U) Finset.univ
    intro i _
    have hf : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ) ∞ (fun z : M × 𝔼 => b.coord i z.2) :=
      (b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd
    exact hf.smul_bundle (F := 𝔼) (V := (TangentSpace (𝓡 n) : M → Type _))
      (b := fun z : M × 𝔼 => z.1) (s := fun z => X i z.1) ((X i).contMDiff.comp hb)
  · intro u
    simpa only [U,hX,Module.Basis.coord_apply,map_sum,map_smul] using
      congrArg L (b.sum_repr u)

end ShortArc

end Paper
end AncientKRF
end
