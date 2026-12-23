import KRFRank.Shift

/-! # Realizing the marked metric as an interior slice of a κ-solution -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}


attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle



open Set

theorem marked_interior (c : Seed B) :
    ∃ G : AncientFlow (𝓡 n) (space c).M, G.S.metric (-(1/2)) = (space c).metric ∧
      G.KappaSolution (complex c) κ := by
  have he (s : ℝ) (hs : s ≤ 0) : s+1/2 < 1 := by linarith
  let G : AncientFlow (𝓡 n) (space c).M :=
    { S := ⟨fun t => metric c (t+1/2)⟩
      complete := fun t ht => ⟨complete c _ (he t ht)⟩
      smooth := by
        let φ := fun p : ℝ × (space c).M => (p.1+1/2,p.2)
        have hf : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 n)) (𝓘(ℝ,ℝ).prod (𝓡 n)) ∞ φ :=
          (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
        exact ContMDiffOn.comp (joint_smooth c) hf.contMDiffOn
          (fun _ hp => ⟨he _ hp.1,mem_univ _⟩)
      equation := fun t ht x v w =>
        ((evolution c _ (he t ht) x v w).comp_add_const t (1/2)).hasDerivWithinAt }
  refine ⟨G,?_,fun t ht => kahler c _ (he t ht),fun t ht => bk c _ (he t ht),
    ⟨B.C/(1/2),div_nonneg B.cp.le (by norm_num),?_⟩,
    fun t ht => noncollapsed c _ (he t ht)⟩
  · change metric c (-(1/2)+1/2) = _
    rw [neg_add_cancel,initial]
  intro t ht x
  exact (bounded c _ (he t ht) x).trans
    (div_le_div_of_nonneg_left B.cp.le (by norm_num) (by linarith))

end Backward
end AncientKRF
end
