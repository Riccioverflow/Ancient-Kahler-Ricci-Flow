import KRFPropagation.Capture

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
set_option maxHeartbeats 1450000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ} (c : Seed B)

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] in
/-- In the rescaled metric the parabolic radius becomes a fixed spatial radius. -/
theorem change_radius [ConnectedSpace M] {T : ℝ} (hT : 0 < T) (o y : M)
    (hr : Harnack.Height.radius F.S o (-T) y < A * Real.sqrt T) :
    y ∈ riemannianBallOf ((F.dilate hT).metric 0) o A := by
  rw [F.dilate_metric,zero_sub,mul_neg_one]
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have h0 : Real.sqrt (T⁻¹)*(A*Real.sqrt T) = A := by
    rw [Real.sqrt_inv]
    field_simp
  have hp : 0 < A*Real.sqrt T := lt_of_le_of_lt (show 0 ≤ Harnack.Height.radius F.S o (-T) y from ENNReal.toReal_nonneg) hr
  rw [← h0,riemannianBallOf_scaleMetric]
  change riemannianEDistOf (F.S.metric (-T)) o y < ENNReal.ofReal (A*Real.sqrt T)
  have hu := (ENNReal.ofReal_lt_ofReal_iff hp).mpr hr
  unfold Harnack.Height.radius at hu
  rwa [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)] at hu

/-- The hypothesis is on actual target balls. -/
def Visible (B : Train F J κ) (A δ : ℝ) :=
  ∀ᶠ i in atTop, ∃ y ∈ riemannianBallOf ((B.term i).metric 0) (B.p i) A,
    δ ≤ (B.term i).scalar 0 y

/-- The extra extraction at the anchor time leaves its limiting metric unchanged.
The high points in the given manifolds need not be image points a priori. -/
theorem positive_in_limit {δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (h : Visible B A δ) :
    ∃ x ∈ riemannianClosedBallOf ((limit c).metric (-1)) (space c).basepoint (2*A),
        δ/2 ≤ (limit c).scalar (-1) x := by
  let _ : T2Space (TangentBundle (𝓡 n) (space c).M) := (space c).t2TangentBundle
  let _ : ConnectedSpace M := c.sourceConn
  let _ : ConnectedSpace (space c).M := c.targetConn
  have hz : (limit c).metric (-1) = (space c).metric := by
    change metric c (-1+1) = _
    rw [neg_add_cancel,initial]
  change ∃ x ∈ riemannianClosedBallOf ((limit c).metric (-1)) (space c).basepoint (2*A),
    δ/2 ≤ metricScalarAt ((limit c).metric (-1)) x
  rw [hz]
  let ψ : ℕ → ℕ := id
  have hp : StrictMono ψ := strictMono_id
  let C := B.reindex (c.compactness.strictMono.comp hp)
  let d : CanonicalMetricCompactness (C.pointed zero_lt_one).atZero :=
    Initial.reindex c.toCanonicalMetricCompactness hp
  have ht : (0:ℝ) ∈ Set.Ioo (-1) 1 := ⟨by norm_num,zero_lt_one⟩
  have hh := Fields.marked_of_canonical (X := C.pointed zero_lt_one) d
    ht rfl (C.complete zero_lt_one) (C.bounded zero_lt_one)
  obtain ⟨φ,hφ,g,_,hg,hc,_,_,_,hctl,_⟩ := hh
  have hgc : RiemannianMetricComplete (g 0) := ⟨hc 0 ht⟩
  let K := riemannianClosedBallOf (g 0) (space c).basepoint ((1+1)*(3*A+2))
  let D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    fun i => (maps c).partialDiffeomorph (ψ (φ i))
  have hu : ∀ᶠ i in atTop, Volume.Close (g 0)
      ((C.term (φ i)).metric 0) (D i) K (min (1/(1+1)) (δ/2)) :=
    hctl 0 ht K (hgc.closedEBall_isCompact _ _) _ (lt_min (by norm_num) (by positivity))
  have hlarge := ((c.compactness.strictMono.comp hp).comp hφ).tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := (hu.and (hlarge.eventually h)).exists
  change g 0 = (space c).metric at hg
  rw [← hg]
  refine Volume.capture _ hgc _ ha _ (D i) hi ?_
  rw [show D i (space c).basepoint = C.p (φ i) from (maps c).basepoint_map (ψ (φ i))]
  exact hi'

end Backward
end AncientKRF
