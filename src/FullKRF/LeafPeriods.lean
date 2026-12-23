import FullKRF.SheetMotion
import DifferentialGeometry.Geometry.Metric.Comparison.BallCapture

/-! # Homology and equality of integrals in Lemma 3.9 -/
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

open DifferentialGeometry.Topology
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε a R S : ℝ} {m : ℕ} {A B : LeafProduct H}


variable {K : TangentJ (𝓡 n) N} 
omit [SigmaCompactSpace M]
open FormPower
variable {l : ℕ} {L : TangentJ (𝓡 B.d) B.X}


/-- Lemma 3.9 for the full leaves of a given factor. The comparison can use a
rescaled metric, while the integral uses the original Kähler form. -/
theorem lemma_3_9 {G' : SmoothRiemannianMetric (𝓡 n) M}
    (k : IsKahler G J) (C : PointedComparison G' x H y ε)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a)
    (hA : A.Einstein m S) (hS : 1/(m:ℝ) ≤ S) (hB : B.Einstein m R) (hR : a ≤ R)
    (hL : IsKahler B.g L) (hd : 2*l = B.d)
    {p q : M} (hp : p ∈ C.region (A.tube y (ε⁻¹/4))) (hq : q ∈ C.region (A.tube y (ε⁻¹/4))) :
    let U := A.tube y (ε⁻¹/2)
    ∃ (hu : U ⊆ C.V) (hp' : p ∈ C.U) (hq' : q ∈ C.U)
      (h₁ : ∀ b, B.leaf (C.φ ⟨p,hp'⟩).val b ∈ U)
      (h₂ : ∀ b, B.leaf (C.φ ⟨q,hq'⟩).val b ∈ U),
      let f := C.leafMap B hu ⟨p,hp'⟩ h₁
      let g := C.leafMap B hu ⟨q,hq'⟩ h₂
      f.Homotopic g ∧ (∀ i : ℕ, integralSingularHomologyMap i f = integralSingularHomologyMap i g) ∧
        period hL hd G J (Subtype.val ∘ f) = period hL hd G J (Subtype.val ∘ g) := by
  obtain ⟨hu,hp',hq',h₁,h₂,hhom,hh⟩ := lemma_3_9_homology C ha hs hA hS hB hR hp hq
  refine ⟨hu,hp',hq',h₁,h₂,hhom,hh,?_⟩
  obtain ⟨_,hpv⟩ := hp
  obtain ⟨_,hqv⟩ := hq
  have he := C.positive
  obtain ⟨h₃,h₄,_⟩ := tube_margins he hs
  have hr : 0 < ε⁻¹ / 3 := by positivity
  have hi : A.tube y (ε⁻¹/4) ⊆ riemannianBallOf H y (ε⁻¹/3) :=
    A.tube_subset_ball (hA.maximal_small hS) (leafDiameter_nonneg _ _) (by positivity) h₃
  have ho : IsOpen (riemannianBallOf H y (ε⁻¹/3)) :=
    isOpen_lt (Metric.Comparison.continuous_riemannianEDistOf H y) continuous_const
  have hc := (isPathConnected_riemannianBallOf H y hr).isConnected.isPreconnected
  exact C.sheet_period_region k hL hd ho hc
    (fun _ hb => B.contains (hB.small ha hR) (leafDiameter_nonneg _ _) hr h₄
      ((A.ball_subset_tube y _).trans hu) hb) (hi hpv) (hi hqv)

end Paper
end AncientKRF
end
