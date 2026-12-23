import FullKRF.WindowObstruction
import FullKRF.WindowBalls
import FullKRF.PassGrowth
import FullKRF.AncientGrowth

/-! # A normalized blow-up cannot have Euclidean growth on expanding windows -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}


def WindowSequence.Growth (B : WindowSequence.{u} n κ) : Prop :=
  ∀ i : ℕ, ∀ s ∈ Icc (-(i:ℝ)) 0,
    ∀ x ∈ riemannianClosedBallOf ((B.S i).metric 0) (B.point i) i,
    ∀ r : ℝ, 0 < r → r ≤ (i:ℝ) →
      ENNReal.ofReal (κ * r ^ n) ≤ Factor.vol ((B.S i).metric s) x r

namespace WindowExtraction
variable (c : WindowExtraction B) [NeZero n]

theorem growth (h : B.Growth) (ht : t ≤ 0) (x : c.P.M) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ n ≤ Factor.vol (c.S.metric t) x r := by
  let : ConnectedSpace c.P.M := c.connected
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let d := riemannianEDistOf (c.S.metric 0) c.P.basepoint x
  let a := d.toReal + 1
  have ha : 0 < a := by unfold a; positivity
  have hx : x ∈ riemannianClosedBallOf (c.S.metric 0) c.P.basepoint a := by
    change d ≤ ENNReal.ofReal a
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDistOf_ne_top (c.S.metric 0) c.P.basepoint x)).mpr
      (show d.toReal < a by unfold a; linarith) |>.le
  conv_lhs => rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)]
  apply Volume.pass_growth (X := fun i => B.M (c.index i)) _ (c.complete_slice ht)
    (fun i => (B.S (c.index i)).metric t) c.chart (c.close ht) x r hr
  intro s hs
  have hi : Tendsto (fun i => (c.index i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp c.increasing.tendsto_atTop
  filter_upwards [c.forward ha (lt_add_one a),hi.eventually (eventually_ge_atTop (a+1)),
    hi.eventually (eventually_ge_atTop (-t)),hi.eventually (eventually_ge_atTop s)]
      with i hf h₁ h₂ h₃
  have hy := hf (mem_image_of_mem _ hx)
  have hti : t ∈ Icc (-(c.index i:ℝ)) 0 := ⟨neg_le.mp h₂,ht⟩
  rw [finrank_euclideanSpace_fin,← ENNReal.ofReal_pow hs.le,← ENNReal.ofReal_mul B.positive.le]
  exact h _ _ hti _ (riemannianBallOf_subset_riemannianClosedBallOf_of_le _ _ h₁ hy) _ hs h₃

end WindowExtraction

theorem WindowSequence.no_growth [NeZero n] {m : ℕ} (hd : n = 2*m)
    (h : B.Growth) (hv : ∀ i, (B.S i).scalar 0 (B.point i) = 1) : False := by
  obtain ⟨c⟩ := B.extract
  let : ConnectedSpace c.P.M := c.connected
  have hk : KahlerData c.ancient c.complex κ := by
    refine ⟨fun _ ht => c.kahler ht,fun _ ht => c.bk ht,fun t ht =>
      ⟨B.positive,fun p r hr _ => ?_⟩⟩
    rw [finrank_euclideanSpace_fin]
    exact c.growth h ht p r hr
  exact hk.no_growth hd (Nat.pos_of_ne_zero (NeZero.ne _)) c.P.basepoint
    (c.value le_rfl hv) (c.growth h le_rfl)

end Paper
end AncientKRF
end
