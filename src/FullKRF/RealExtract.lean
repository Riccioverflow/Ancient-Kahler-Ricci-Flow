import FullKRF.RealWindow
import FullKRF.RealPositive

/-! # Locally uniform convergence on a space-time window
Adapted from H03-continue KRFSpacetime.{Comparison,Extract}.
-/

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
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] in
theorem Train.control (B : Train F κ) : RealControl F :=
  ⟨B.sol.pic.nonneg,B.sol.bounded⟩

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] in
theorem anchor_metric (B : Train F κ) (i : ℕ) :
    (B.term i).metric 0 = Reduced.slice F 0 (B.pos i) := by
  change (F.dilate (B.pos i)).metric 0 = _
  rw [F.dilate_metric,Reduced.slice,zero_sub,mul_neg_one,zero_sub]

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
    (riemannianEDistOf (Reduced.slice F 0 (B.pos (index c i))) (compare c i x) (compare c i y)).toReal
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
      (riemannianEDistOf (Reduced.slice F 0 (B.pos (index c i))) p (compare c i x)).toReal ≤ 2*R := by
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
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.decay
  obtain ⟨δ,hd,hm⟩ := joint_modulus B.control k (2*U) hε
  refine ⟨δ,hd,?_⟩
  filter_upwards [anchor_control c U hu] with i hi
  intro x hx r hr s hs he
  have hx' := anchor_radius c p hp hu hi x
    (Metric.closedBall_subset_closedBall (le_max_left R 0) (hR hx))
  rw [← Real.dist_eq]
  exact hm 0 le_rfl _ (B.pos (index c i)) p (compare c i x) (compare c i x) r hr s hs hx' hx'
    he.le (by rw [riemannianEDistOf_self, ENNReal.toReal_zero]; exact hd.le)

end RealBackward
end AncientKRF
end

/-! # Space-time extraction on a refinement of the marked-slice sequence

Extend in time by clamping to the window. This puts the extraction on
the product of the limiting manifold and the whole real line. The maps
only have to be regular on each fixed compact set for large indices.
-/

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
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

private def clipTime (r : ℝ) := max (1/2 : ℝ) (min r 2)

private theorem clip_mem (r : ℝ) : clipTime r ∈ Icc (1/2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem clip_eq {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 2) : clipTime r = r := by
  rw [clipTime, min_eq_left hr.2, max_eq_right hr.1]

private theorem clip_le (r s : ℝ) : |clipTime r - clipTime s| ≤ dist r s := by
  rw [Real.dist_eq]
  unfold clipTime
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- An arbitrary prior subsequence is allowed. Both the limiting flow and
the spatial comparison maps stay fixed. -/
theorem extract_window (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (ℓ : ℝ → (space c).M → ℝ), StrictMono φ ∧
      WindowLimit c p (ψ ∘ φ) ℓ := by
  let P := space c
  let : PseudoMetricSpace P.M := anchorMetric c
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P.M
  let q : ℝ × P.M := (1,P.basepoint)
  let u := fun (i : ℕ) (z : ℝ × P.M) => L c p i (clipTime z.1) z.2
  have sndBall {R : ℝ} {x : ℝ × P.M} (hx : x ∈ Metric.closedBall q R) :
      x.2 ∈ Metric.closedBall P.basepoint R :=
    (le_max_right (dist x.1 q.1) (dist x.2 q.2)).trans
      (show max (dist x.1 q.1) (dist x.2 q.2) ≤ R from hx)
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.decay
  have uniform (R : ℝ) (hr : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
      ∃ d > (0:ℝ), ∀ i, AnchorControl c R i →
        ∀ x ∈ Metric.closedBall q R, ∀ y ∈ Metric.closedBall q R,
          dist x y < d → dist (u i x) (u i y) < ε := by
    obtain ⟨η,hη,hm⟩ := joint_modulus B.control k (2*R) hε
    refine ⟨η/2,half_pos hη,?_⟩
    intro i hi x hx y hy he
    rw [Prod.dist_eq,max_lt_iff] at he
    exact hm 0 le_rfl _ (B.pos (index c i)) p (compare c i x.2) (compare c i y.2)
      _ (clip_mem x.1) _ (clip_mem y.1)
      (anchor_radius c p hp hr hi x.2 (sndBall hx)) (anchor_radius c p hp hr hi y.2 (sndBall hy))
      ((clip_le _ _).trans (by linarith only [he.1,hη]))
      ((hi x.2 (sndBall hx) y.2 (sndBall hy)).trans (by linarith only [he.2]))
  have hc (R : ℝ) (hr : 0 ≤ R) :
      ∀ᶠ i in atTop, ContinuousOn (u (ψ i)) (Metric.closedBall q R) := by
    filter_upwards [hψ.tendsto_atTop.eventually (anchor_control c R hr)] with i hi
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨d,hd,hu⟩ := uniform R hr ε hε
    exact ⟨d,hd,fun y hy hdist => hu _ hi y hy x hx hdist⟩
  have hb (x : ℝ × P.M) : ∃ C : ℝ, ∀ᶠ i in atTop, |u (ψ i) x| ≤ C := by
    let R := dist x.2 P.basepoint
    have hr : 0 ≤ R := dist_nonneg
    refine ⟨K^2+(windowFactor K * (2*R))^2/4,?_⟩
    filter_upwards [hψ.tendsto_atTop.eventually (anchor_control c R hr)] with i hi
    exact window_bound B.control k le_rfl (B.pos (index c (ψ i))) p (compare c (ψ i) x.2)
      (anchor_radius c p hp hr hi x.2 (Metric.mem_closedBall.mpr le_rfl)) (clip_mem x.1)
  obtain ⟨φ,g,hφ,hg⟩ := Reduced.exhaust_ascoli q (fun i => u (ψ i)) hc hb (by
    intro R hr ε hε
    obtain ⟨d,hd,hu⟩ := uniform R hr.le ε hε
    exact ⟨d,hd,hψ.tendsto_atTop.eventually
      ((anchor_control c R hr.le).mono fun i hi => hu i hi)⟩)
  refine ⟨φ,fun t x => g (t,x),hφ,hψ.comp hφ,g.continuous.continuousOn,?_⟩
  intro A hA
  apply (hg _ (isCompact_Icc.prod hA)).congr
  refine Eventually.of_forall fun i z hz => ?_
  change L c p (ψ (φ i)) (clipTime z.1) z.2 = L c p (ψ (φ i)) z.1 z.2
  rw [clip_eq hz.1]

/-- Preserve the exact H03 potential at τ = 1, including its additive constant. -/
theorem spacetime_potential (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)) (hf : AtOne c p ψ f) :
    ∃ (φ : ℕ → ℕ) (ℓ : ℝ → (space c).M → ℝ),
      StrictMono φ ∧ WindowLimit c p (ψ ∘ φ) ℓ ∧ ℓ 1 = ⇑f := by
  obtain ⟨φ,ℓ,hφ,hℓ⟩ := extract_window c p hp hf.1
  refine ⟨φ,ℓ,hφ,hℓ,?_⟩
  funext x
  have h1 : (1:ℝ) ∈ Icc (1/2 : ℝ) 2 := by norm_num
  have hu := (hℓ.2.2 {x} isCompact_singleton).tendsto_at
    (x := (1,x)) ⟨h1,mem_singleton x⟩
  have hv := ((hf.2 {x} isCompact_singleton).tendsto_at (mem_singleton x)).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique hu hv

end RealBackward
end AncientKRF
end
