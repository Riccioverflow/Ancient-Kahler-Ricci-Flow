import KRFFactor.Sequence

/-! # A common set of comparison maps at the reference time -/
noncomputable section
open Bundle Manifold Set Filter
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
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}


structure MarkedLimit (F : AncientFlow (𝓡 n) M) (o : M) (ht : ∀ i, 0 < T i) where
  P : PointedRiemannianManifold.{u} (𝓡 n)
  conn : ConnectedSpace P.M
  complete : RiemannianMetricComplete P.metric
  σ : ℕ → ℕ
  mono : StrictMono σ
  D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) P.M M ∞
  center : ∀ i, D i P.basepoint = o
  close : ∀ K : Set P.M, IsCompact K → ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    Volume.Close P.metric ((F.dilate (ht (σ i))).metric 0) (D i) K ε
  conv : ∀ x : P.M, ∀ v w : TangentSpace (𝓡 n) x,
    Tendsto (fun i => ((F.dilate (ht (σ i))).metric 0).inner (D i x)
      (mfderiv (𝓡 n) (𝓡 n) (D i) x v) (mfderiv (𝓡 n) (𝓡 n) (D i) x w))
        atTop (𝓝 (P.metric.inner x v w))
  models : Models P.metric (fun i x v w => ((F.dilate (ht (σ i))).metric 0).inner (D i x)
    (mfderiv (𝓡 n) (𝓡 n) (D i) x v) (mfderiv (𝓡 n) (𝓡 n) (D i) x w))
  riemann : ∀ x : P.M, Tendsto (fun i =>
    rmNorm ((F.dilate (ht (σ i))).metric 0) (D i x)) atTop (𝓝 (rmNorm P.metric x))
  tensor : ∀ x : P.M, ∀ v w z u : TangentSpace (𝓡 n) x,
    Tendsto (fun i =>
      let L := mfderiv (𝓡 n) (𝓡 n) (D i) x
      paperRm ((F.dilate (ht (σ i))).metric 0) (D i x) (L v) (L w) (L z) (L u))
        atTop (𝓝 (paperRm P.metric x v w z u))

def WindowWitness (c : MarkedLimit F o ht) {a : ℝ} (ha : 0 < a) : Prop :=
  ∃ (g : ℝ → SmoothRiemannianMetric (𝓡 n) c.P.M)
    (hs : RicciFlow.IsSolutionOn ({metric := g} :
      SolutionFamily (I := 𝓡 n) (M := c.P.M)) (Backward.window ha)),
    g 0 = c.P.metric ∧ (∀ s ∈ Ioo (-a) 1, RiemannianMetricComplete (g s)) ∧
      ∃ h : SmoothCGHConverges (sequence F o ht ha)
        (flowOfMetric (Backward.window ha) c.P g hs) c.σ,
        ∀ i, h.spatial.maps.map i = c.D i

theorem marked_limit [ConnectedSpace M] (hi : F.IsTypeI) (o : M) (ht : ∀ i, 0 < T i)
    {a r v : ℝ} (ha : 0 < a) (hr : 0 < r) (hv : 0 < v)
    (hl : ∀ i, ENNReal.ofReal v ≤ vol ((F.dilate (ht i)).metric 0) o r) :
    ∃ c : MarkedLimit F o ht, WindowWitness c ha := by
  obtain ⟨C,hC⟩ := sequence_seed hi o ht ha hr hv hl
  let P := C.compactness.limit
  let Φ := pointedCGHMapsOfManifold (sequence F o ht ha) P
    C.compactness.subseq C.compactness.maps
  have h0 : (0:ℝ) ∈ Ioo (-a) 1 := ⟨neg_neg_of_pos ha,zero_lt_one⟩
  have hh := Fields.marked_of_canonical (X := sequence F o ht ha)
    C h0 rfl (sequence_complete F o ht ha) (sequence_bounded hi o ht ha)
  obtain ⟨φ,hφ,g,hs,hz,hc,hm,hrm,htensor,hctl,hmodels,hd⟩ := hh
  obtain ⟨hsm,he⟩ := (hd g (Set.eqOn_refl _ _)).2 hs
  let D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) P.M M ∞ :=
    fun i => Φ.partialDiffeomorph (φ i)
  change g 0 = P.metric at hz
  refine ⟨⟨P,hC,?_,C.compactness.subseq ∘ φ,C.compactness.strictMono.comp hφ,D,
    fun i => Φ.basepoint_map (φ i),?_,?_,?_,?_,?_⟩,
    g,hs,hz,fun t ht => ⟨hc t ht⟩,hsm,he⟩
  · rw [← hz]
    exact ⟨hc 0 h0⟩
  · rw [← hz]
    exact hctl 0 h0
  · rw [← hz]
    exact hm 0 h0
  · rw [← hz]
    exact hmodels 0 h0
  · rw [← hz]
    exact hrm 0 h0
  · rw [← hz]
    exact htensor 0 h0

theorem MarkedLimit.nonflat [ConnectedSpace M] (c : MarkedLimit F o ht)
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    {a : ℝ} (ha : a ≤ 0) {z : M} (hz : metricRm04At (F.S.metric a) z ≠ 0)
    (hu : Tendsto T atTop atTop) :
    ∃ x, 0 < metricScalarAt c.P.metric x ∧ metricRm04At c.P.metric x ≠ 0 :=
  nonflat_limit hk hb hi ha hz o (fun i => ht (c.σ i)) (hu.comp c.mono.tendsto_atTop)
    c.P.metric c.complete c.P.basepoint c.D c.center c.close

end AncientKRF.Factor
end
