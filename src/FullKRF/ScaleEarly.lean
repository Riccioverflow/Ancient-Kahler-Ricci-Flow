import FullKRF.ScaleFactors

/-! # Bishop cancellation at the comparison time of equation (2.3) -/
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
open Factor

theorem FlowSplit.early (S : FlowSplit F) (h : F.Noncollapsed κ)
    {A : ℝ} (hA : 1 ≤ A)
    (hR : ∀ t ≤ 0, ∀ x, F.S.scalar t x ≤ A/(1-t))
    (ht : t ≤ 0) {r : ℝ} (hr : 0 < r) (p : S.A.X) (q : S.B.X) :
    ENNReal.ofReal (κ / unitVol S.l) * ENNReal.ofReal r^S.k ≤
        vol (S.A.flow.S.metric (t-A*r^2)) p r ∧
      ENNReal.ofReal (κ / unitVol S.k) * ENNReal.ofReal r^S.l ≤
        vol (S.B.flow.S.metric (t-A*r^2)) q r := by
  let s := t-A*r^2
  have hpos := zero_lt_one.trans_le hA
  have hs : s ≤ 0 := (sub_le_self t (by positivity : 0 ≤ A*r^2)).trans ht
  have he (x : M) : F.S.scalar s x ≤ 1/r^2 := by
    apply (hR s hs x).trans
    rw [div_le_div_iff₀ (by linarith : 0 < 1-s) (by positivity)]
    unfold s; linarith
  have hk := (h s hs).1
  have hv : ENNReal.ofReal κ * ENNReal.ofReal r ^ (S.k + S.l) ≤
      vol (S.A.flow.S.metric s) p r * vol (S.B.flow.S.metric s) q r := by
    refine le_trans ?_ (product_ball _ _ p q r)
    rw [← S.metric s hs,S.dim,vol,Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross]
    have h₁ := (h s hs).2 (S.e (p,q)) r hr (fun x _ => he x)
    rwa [finrank_euclideanSpace_fin] at h₁
  refine ⟨cancel_factor hk (unitVol_pos _) hr hv (S.B.upper_volume S.right hs q hr),?_⟩
  rw [Nat.add_comm,mul_comm (vol _ p _)] at hv
  exact cancel_factor hk (unitVol_pos _) hr hv (S.A.upper_volume S.left hs p hr)

end Paper
end AncientKRF
end
