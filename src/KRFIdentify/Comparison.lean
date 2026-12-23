import KRFIdentify.Charts
import KRFIdentify.Regularity
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Uniqueness of pointed smooth limits with isometric targets -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
namespace AncientKRF.Identify
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : ℕ → SmoothRiemannianMetric I N}
  {p : M} {q : N} {D : ℕ → PartialDiffeomorph I I M N ∞}

universe v
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : Type*} [TopologicalSpace A] {J : ModelWithCorners ℝ F A} [J.Boundaryless]
  {X Y : Type v} [TopologicalSpace X] [ChartedSpace A X] [IsManifold J ∞ X]
  [T2Space X] [TopologicalSpace Y] [ChartedSpace A Y] [IsManifold J ∞ Y] [T2Space Y]
  {k : SmoothRiemannianMetric J X} {l : ℕ → SmoothRiemannianMetric J Y}
  {r : X} {s : Y} {B : ℕ → PartialDiffeomorph J J X Y ∞}

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)] [NeZero (Module.finrank ℝ F)]
  [SigmaCompactSpace X] [ConnectedSpace X] [T2Space (TangentBundle J X)]

/-- The target isometries may use a different model with corners.
The limit diffeomorphism identifies the metrics and the basepoints. -/
theorem Charts.identify (a : Charts g p h q D) (b : Charts k r l s B)
    (hg : RiemannianMetricComplete g) (hk : RiemannianMetricComplete k)
    (e : N ≃ₘ⟮I,J⟯ Y) (he : e q = s)
    (hm : ∀ i, pullbackMetricCross (l i) e = h i) :
    ∃ Φ : M ≃ₘ⟮I,J⟯ X, Φ p = r ∧ pullbackMetricCross k Φ = g := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace J X
  let : T3Space M := inferInstance
  let : T3Space X := inferInstance
  let : MetricSpace M := inducedMetricSpace g
  let : MetricSpace X := inducedMetricSpace k
  obtain ⟨a'⟩ := a.realize hg
  obtain ⟨b'⟩ := b.realize hk
  have hb : Nonempty (Realization (fun i => riemannianEDistOf (h i)) (fun _ => q) r) := by
    have H := b'.relabel e.toEquiv
    have hq : (fun _ : ℕ => e.toEquiv.symm s) = (fun _ => q) := by
      funext i
      exact e.symm_apply_eq.mpr he.symm
    have hd : (fun i x y => riemannianEDistOf (l i) (e.toEquiv x) (e.toEquiv y)) =
        (fun i => riemannianEDistOf (h i)) := by
      funext i x y
      rw [← hm i]
      exact (riemannianEDistOf_pullbackMetricCross (l i) e x y).symm
    rwa [hq,hd] at H
  obtain ⟨f,hf,_⟩ := a'.unique hb.some
  obtain ⟨Φ,hΦ,hmetric⟩ := diffeomorph_of_dist hg hk f.toHomeomorph f.dist_eq
  exact ⟨Φ,(hΦ p).trans hf,hmetric⟩

end AncientKRF.Identify
end
