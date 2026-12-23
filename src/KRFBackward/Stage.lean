import KRFDilation

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 700000
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train F J κ)

def Train.reindex {τ : ℕ → ℕ} (ht : StrictMono τ) : Train F J κ :=
  ⟨B.sol,B.T ∘ τ,fun i => B.pos (τ i), B.large.comp ht.tendsto_atTop,B.p ∘ τ,
    B.C,B.cp,fun i => B.curvature (τ i)⟩

structure Seed extends CanonicalMetricCompactness (B.pointed zero_lt_one).atZero where
  sourceConn : ConnectedSpace M
  targetConn : ConnectedSpace toCanonicalMetricCompactness.compactness.limit.M

theorem seed_exists [ConnectedSpace M] :
    Nonempty (Seed B) := by
  obtain ⟨hi⟩ := B.inj zero_lt_one
  obtain ⟨c,hc⟩ := canonicalSeed (show (0 : ℝ) ∈ Set.Ioo (-1) 1 from ⟨by norm_num, zero_lt_one⟩)
    (B.pointed zero_lt_one) rfl (B.complete zero_lt_one) (B.bounded zero_lt_one) hi
    (fun _ => ‹ConnectedSpace M›)
  exact ⟨c,‹ConnectedSpace M›,hc⟩

variable {B} (c : Seed B)

abbrev space := c.compactness.limit

def maps := pointedCGHMapsOfManifold (I := 𝓡 n) (B.pointed zero_lt_one)
  (space c) c.compactness.subseq c.compactness.maps

def pull (k : ℕ) (t : ℝ) (x : (space c).M) (v w : TangentSpace (𝓡 n) x) : ℝ :=
  let f : (space c).M → M := (maps c).map k
  ((B.term (c.compactness.subseq k)).metric t).inner (f x)
    (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)

def pullTensor (k : ℕ) (t : ℝ) (x : (space c).M) (v w z u : TangentSpace (𝓡 n) x) : ℝ :=
  let f : (space c).M → M := (maps c).map k
  let D := mfderiv (𝓡 n) (𝓡 n) f x
  paperRm ((B.term (c.compactness.subseq k)).metric t) (f x) (D v) (D w) (D z) (D u)

/-- The finite-window witness records the original marked dilations on its interval.
No uniqueness theorem for Ricci flows is assumed. -/
structure Stage (ha : 0 < A) where
  σ : ℕ → ℕ
  mono : StrictMono σ
  g : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M
  sol : DifferentialGeometry.RicciFlow.IsSolutionOn
    ({metric := g} : SolutionFamily (I := 𝓡 n) (M := (space c).M)) (window ha)
  zero : g 0 = (space c).metric
  complete : ∀ t ∈ Set.Ioo (-A) 1,
    MetricComplete ({space c with metric := g t} : PointedRiemannianManifold (I := 𝓡 n))
  nc : ∀ t ∈ Set.Ioo (-A) 1, SliceNoncollapsed (g t) κ
  bounds : ∀ t ∈ Set.Ioo (-A) 1, ∀ x, metricScalarAt (g t) x ∈ Set.Icc (0:ℝ) ((n:ℝ)^2 * (B.C / (1-t)))
  conv : ∀ t ∈ Set.Ioo (-A) 1, ∀ x : (space c).M, ∀ v w : TangentSpace (𝓡 n) x,
    Tendsto (fun i => pull c (σ i) t x v w) atTop (𝓝 ((g t).inner x v w))
  models : ∀ t ∈ Set.Ioo (-A) 1, Models (g t) (fun i => pull c (σ i) t)
  riemann : ∀ t ∈ Set.Ioo (-A) 1, ∀ x : (space c).M,
    Tendsto (fun i => rmNorm ((B.term (c.compactness.subseq (σ i))).metric t)
      ((maps c).map (σ i) x)) atTop (𝓝 (rmNorm (g t) x))
  tensor : ∀ t ∈ Set.Ioo (-A) 1, ∀ x : (space c).M, ∀ v w z u : TangentSpace (𝓡 n) x,
    Tendsto (fun i => pullTensor c (σ i) t x v w z u) atTop (𝓝 (paperRm (g t) x v w z u))
  uniform : ∀ G : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M, Set.EqOn G g (Set.Ioo (-A) 1) →
    ∀ K : Set (space c).M, IsCompact K → ∀ p : ℕ, ∀ u v : ℝ, Set.Icc u v ⊆ Set.Ioo (-A) 1 →
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t ∈ Set.Icc u v,
        Fields.Open.chartError (maps c) (σ k) G K p t < ε
  smooth : ∃ (C : Train F J κ) (φ : ℕ → ℕ), StrictMono φ ∧
    (∀ i, C.T (φ i) = B.T (c.compactness.subseq (σ i)) ∧
          C.p (φ i) = B.p (c.compactness.subseq (σ i)) ∧
          C.term (φ i) = B.term (c.compactness.subseq (σ i))) ∧
    ∀ G : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M, Set.EqOn G g (Set.Ioo (-A) 1) →
      ∀ hG : DifferentialGeometry.RicciFlow.IsSolutionOn
        ({metric := G} : SolutionFamily (I := 𝓡 n) (M := (space c).M)) (window ha),
      ∃ H : SmoothCGHConverges (C.pointed ha) (flowOfMetric (window ha) (space c) G hG) φ,
        ∀ k, H.spatial.maps.map k = (maps c).map (σ k)

theorem extract (ha : 0 < A) {τ : ℕ → ℕ} (ht : StrictMono τ) :
    ∃ S : Stage c ha, ∃ f : ℕ → ℕ, StrictMono f ∧ S.σ = τ ∘ f := by
  let ψ := τ
  have hp : StrictMono ψ := ht
  let C := B.reindex (c.compactness.strictMono.comp hp)
  let d : CanonicalMetricCompactness (C.pointed ha).atZero := Initial.reindex c.toCanonicalMetricCompactness hp
  have hh := Fields.marked_of_canonical (X := C.pointed ha) d
    (show (0 : ℝ) ∈ Set.Ioo (-A) 1 from ⟨neg_neg_of_pos ha, zero_lt_one⟩) rfl
    (C.complete ha) (C.bounded ha)
  obtain ⟨φ,hφ,g,hs,hz,hc,hm,hrm,htensor,hctl,hmodels,hd⟩ := hh
  obtain ⟨hsm,_⟩ := (hd g (Set.eqOn_refl _ _)).2 hs
  let D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    fun i => (maps c).partialDiffeomorph (ψ (φ i))
  let _ : T2Space (TangentBundle (𝓡 n) (space c).M) := (space c).t2TangentBundle
  let _ : ConnectedSpace M := c.sourceConn
  let _ : ConnectedSpace (space c).M := c.targetConn
  refine ⟨⟨ψ ∘ φ, hp.comp hφ, g, hs, hz, hc, ?_, fun t ht x => Train.limit_bounds (B := C) (ha := ha) hsm ht x, ?_, ?_, ?_, ?_, ?_,
    C, φ, hφ, fun i => ⟨rfl,rfl,rfl⟩, ?_⟩, φ, hφ, rfl⟩
  · intro t ht
    change SliceNoncollapsed (show SmoothRiemannianMetric (𝓡 n) (space c).M from g t) κ
    refine Volume.pass _ ⟨hc t ht⟩ (fun i => (C.term (φ i)).metric t)
      (fun i => C.nc (φ i) ht.2) D ?_
    intro K hK δ hδ
    exact hctl t ht K hK δ hδ
  · intro t h x v w
    exact hm t h x v w
  · intro t h
    exact hmodels t h
  · intro t h x
    exact hrm t h x
  · intro t h x v w z u
    exact htensor t h x v w z u
  · intro G he
    exact (hd G he).1
  · intro G he hG
    exact (hd G he).2 hG

end Backward
end AncientKRF
