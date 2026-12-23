import KRFSpacetime.Window
import KRFMeasure

/-! # Uniform bounds along H03's original space-time comparison maps -/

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

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

/-- Pulled reduced lengths in backward time, with the same indexing as the flow. -/
def L (c : Seed B) (p : M) (i : ℕ) (τ : ℝ) (x : (space c).M) : ℝ :=
  redLength F.S 0 p (compare c i x) (B.T (index c i) * τ)

/-- Local uniform convergence on the reference slice of the space-time diagonal. -/
def AtOne (c : Seed B) (p : M) (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)) : Prop :=
  StrictMono ψ ∧ ∀ A : Set (space c).M, IsCompact A →
    TendstoUniformlyOn (fun i => L c p (ψ i) 1) f atTop A

/-- The time interval deliberately has 1 in its interior. -/
def WindowLimit (c : Seed B) (p : M) (σ : ℕ → ℕ) (ℓ : ℝ → (space c).M → ℝ) : Prop :=
  StrictMono σ ∧
  ContinuousOn (Function.uncurry ℓ) (Icc (1/2 : ℝ) 2 ×ˢ univ) ∧
  ∀ A : Set (space c).M, IsCompact A →
    TendstoUniformlyOn (fun i => Function.uncurry (L c p (σ i)))
      (Function.uncurry ℓ) atTop (Icc (1/2 : ℝ) 2 ×ˢ A)

abbrev anchorMetric (c : Seed B) : PseudoMetricSpace (space c).M :=
  let : ConnectedSpace (space c).M := c.targetConn
  let : TopologicalSpace.MetrizableSpace (space c).M := Manifold.metrizableSpace (𝓡 n) (space c).M
  (space c).metric.toPseudoMetricSpace

/-- For sufficiently large indices the comparison map is 2-Lipschitz
on the chosen ball, with the distance in the rescaled marked slice. -/
def AnchorControl (c : Seed B) (R : ℝ) (i : ℕ) : Prop :=
  let : PseudoMetricSpace (space c).M := anchorMetric c
  ∀ x ∈ Metric.closedBall (space c).basepoint R, ∀ y ∈ Metric.closedBall (space c).basepoint R,
    (riemannianEDistOf (slice F 0 (B.pos (index c i))) (compare c i x) (compare c i y)).toReal
      ≤ 2 * dist x y

theorem anchor_control (c : Seed B) (R : ℝ) (hr : 0 ≤ R) :
    ∀ᶠ i in atTop, AnchorControl c R i := by
  let P := space c
  let q := P.basepoint
  let : ConnectedSpace P.M := c.targetConn
  let : PseudoMetricSpace P.M := anchorMetric c
  have hg := c.compactness.maps.eventually_edist_map_le_on_closed_ball
    c.compactness.convergence.metrics c.toCanonicalMetricCompactness.reference_eq_limit
    c.compactness.limit_complete q hr (by norm_num : (1:ℝ) < 2)
  have hball (x : P.M) (hx : x ∈ Metric.closedBall q R) :
      x ∈ riemannianClosedBallOf P.metric q R := by
    change edist q x ≤ ENNReal.ofReal R
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hr,dist_comm]
    exact hx
  filter_upwards [(diag_mono c).tendsto_atTop.eventually hg] with i hi
  intro x hx y hy
  have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (riemannianEDistOf_ne_top P.metric x y)) (hi.2 x (hball x hx) y (hball y hy))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] at hd
  rw [← anchor_metric B (index c i)]
  exact hd

theorem anchor_radius (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    {R : ℝ} (hr : 0 ≤ R) {i : ℕ} (hi : AnchorControl c R i) :
    let : PseudoMetricSpace (space c).M := anchorMetric c
    ∀ x ∈ Metric.closedBall (space c).basepoint R,
      (riemannianEDistOf (slice F 0 (B.pos (index c i))) p (compare c i x)).toReal ≤ 2*R := by
  intro inst x hx
  have e := hi (space c).basepoint (Metric.mem_closedBall_self hr) x hx
  rw [centered, hp, dist_comm] at e
  exact e.trans (mul_le_mul_of_nonneg_left (show dist x (space c).basepoint ≤ R from hx)
    (by norm_num))

theorem time_modulus [ConnectedSpace M] (c : Seed B) (p : M) (hp : ∀ i, B.p i = p) :
    ∀ A : Set (space c).M, IsCompact A → ∀ ε : ℝ, 0 < ε →
      ∃ δ > (0 : ℝ), ∀ᶠ i in atTop, ∀ x ∈ A,
        ∀ r ∈ Icc (1/2 : ℝ) 2, ∀ s ∈ Icc (1/2 : ℝ) 2, |r-s| < δ →
          |L c p i r x - L c p i s x| < ε := by
  let : PseudoMetricSpace (space c).M := anchorMetric c
  intro A hA ε hε
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall (space c).basepoint
  let U := max R 0
  have hu : 0 ≤ U := le_max_right _ _
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  obtain ⟨δ,hd,hm⟩ := joint_modulus B.sol k (2*U) hε
  refine ⟨δ,hd,?_⟩
  filter_upwards [anchor_control c U hu] with i hi
  intro x hx r hr s hs he
  have hx' := anchor_radius c p hp hu hi x
    (Metric.closedBall_subset_closedBall (le_max_left R 0) (hR hx))
  rw [← Real.dist_eq]
  exact hm 0 le_rfl _ (B.pos (index c i)) p (compare c i x) (compare c i x) r hr s hs hx' hx'
    he.le (by rw [riemannianEDistOf_self, ENNReal.toReal_zero]; exact hd.le)

end Backward
end AncientKRF
end
