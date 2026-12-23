import FullKRF.BlockPlacement

/-! # The product metric under reassociation of a pair and its complement -/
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

namespace CompactBlock

def regroup (A B : CompactBlock.{u}) (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    (A.X × B.X × M) ≃ₘ⟮(𝓡 A.d).prod ((𝓡 B.d).prod (𝓡 n)),((𝓡 A.d).prod (𝓡 B.d)).prod (𝓡 n)⟯
      ((A.X × B.X) × M) where
  toEquiv := (Equiv.prodAssoc A.X B.X M).symm
  contMDiff_toFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)

omit [SigmaCompactSpace M] in
theorem reassociate (A B : CompactBlock.{u}) (G : SmoothRiemannianMetric (𝓡 n) M) :
    pullbackMetricCross ((A.g.prod B.g).prod G)
      (regroup A B n M) =
      A.g.prod (B.g.prod G) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  let f : A.X × B.X × M → (A.X × B.X) × M := fun x => ((x.1,x.2.1),x.2.2)
  let I := (𝓡 A.d).prod ((𝓡 B.d).prod (𝓡 n))
  let R := ((𝓡 A.d).prod (𝓡 B.d)).prod (𝓡 n)
  have h (u : TangentSpace I p) : mfderiv I R f p u = ((u.1,u.2.1),u.2.2) := by
    have h₁ : MDifferentiableAt I (𝓡 A.d) Prod.fst p := mdifferentiableAt_fst
    have h₂ : MDifferentiableAt I ((𝓡 B.d).prod (𝓡 n)) Prod.snd p := mdifferentiableAt_snd
    have h₃ : MDifferentiableAt ((𝓡 B.d).prod (𝓡 n)) (𝓡 B.d) Prod.fst p.2 :=
      mdifferentiableAt_fst
    have h₄ : MDifferentiableAt ((𝓡 B.d).prod (𝓡 n)) (𝓡 n) Prod.snd p.2 :=
      mdifferentiableAt_snd
    have h' := mfderiv_prodMk (h₁.prodMk (h₃.comp p h₂)) (h₄.comp p h₂)
    rw [mfderiv_prodMk h₁ (h₃.comp p h₂),mfderiv_comp p h₃ h₂,mfderiv_comp p h₄ h₂] at h'
    simp only [I,mfderiv_fst,mfderiv_snd] at h'
    exact DFunLike.congr_fun h' u
  rw [pullbackMetricCross_inner]
  change ((A.g.prod B.g).prod G).inner (f p) (mfderiv I R f p v) (mfderiv I R f p w) = _
  rw [h,h]
  simp only [f,SmoothRiemannianMetric.prod_inner]
  exact add_assoc _ _ _

end CompactBlock

end Paper
end AncientKRF
end
