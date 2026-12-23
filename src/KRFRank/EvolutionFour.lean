import KRFRank.DensityJet
import KRFRank.NoncompactFour

/-! # A scalar heat equation on every noncompact complex surface κ-solution -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}



variable {g : SmoothRiemannianMetric (𝓡 n) M} {x : M}

open TwoPlanes Sphere.Ray

open Harnack.Jets DifferentialGeometry.Geometry.Operator

theorem AncientFlow.KappaSolution.mixed_vanishing_four (hs : F.KappaSolution J κ)
    (hn : ¬CompactSpace M) (hd : n = 4) {t : ℝ} (ht : t < 0)
    {e : Fin 4 → TangentSpace (𝓡 n) x} (he : ProductAt (F.S.metric t) J x e) :
    VanishingMixed (F.S.metric t) x e := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  intro a b h
  exact mixed_derivative (hs.kahler _ ht.le) (hs.bk _ ht.le)
    (hs.pointwise_product_four hn hd ht.le) he h
    (mixed_rough (F := F) hm (fun _ h₁ => hs.sectional_nonnegative_four hn hd h₁.le) ht he h)

/-- The reaction is exactly the scalar curvature times the density.
This holds across multiple Ricci eigenvalues and at zero curvature. -/
theorem AncientFlow.KappaSolution.density_evolution_four (hs : F.KappaSolution J κ)
    (hn : ¬CompactSpace M) (hd : n = 4) {t : ℝ} (ht : t < 0) (p : M) :
    ScalarJet F.S t p (productDensity F) (F.S.scalar t p * productDensity F t p) := by
  obtain ⟨e,he⟩ := hs.pointwise_product_four hn hd ht.le p
  exact density_jet hs ht (by simpa using hd) he (hs.mixed_vanishing_four hn hd ht he)

theorem AncientFlow.KappaSolution.density_four (hs : F.KappaSolution J κ)
    (hn : ¬CompactSpace M) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) (p : M) :
    0 ≤ productDensity F t p ∧ productDensity F t p ≤ (F.S.scalar t p)^2 ∧
    ((∀ z : TangentSpace (𝓡 n) p, z ≠ 0 → 0 < ricciTensor (F.S.metric t) p z z) →
      0 < productDensity F t p) := by
  obtain ⟨e,he⟩ := hs.pointwise_product_four hn hd ht p
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  have hb := (complexBK_iff ((hs.kahler t ht).identities p)).mp (hs.bk t ht p)
  refine ⟨?_,?_,he.density_pos hm⟩
  · rw [productDensity,he.density_eq hm]
    exact mul_nonneg (mul_nonneg (by norm_num) (hb _ _)) (hb _ _)
  · rw [productDensity,density,he.norm hm]
    exact sub_le_self _ (by positivity)

end AncientKRF
end
