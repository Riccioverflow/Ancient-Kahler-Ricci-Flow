import KRFInfinity.End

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
namespace AtInfinity
open scoped Eternal
open Infinity
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train J κ)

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

/-- The finite-window witness records the actual terms of the actual rescaled time translates.
No uniqueness theorem for Ricci flows is assumed. -/
structure Stage (ha : 0 < A) where
  σ : ℕ → ℕ
  mono : StrictMono σ
  g : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M
  sol : DifferentialGeometry.RicciFlow.IsSolutionOn
    ({metric := g} : SolutionFamily (I := 𝓡 n) (M := (space c).M)) (interval ha)
  zero : g 0 = (space c).metric
  complete : ∀ t ∈ Set.Ioo (-A) A,
    MetricComplete ({space c with metric := g t} : PointedRiemannianManifold (I := 𝓡 n))
  nc : ∀ t ∈ Set.Ioo (-A) A, SliceNoncollapsed (g t) κ
  base : metricScalarAt (g 0) (space c).basepoint = 1
  bounds : ∀ t ∈ Set.Ioo (-A) A, ∀ x, metricScalarAt (g t) x ∈ Set.Icc (0:ℝ) 1
  conv : ∀ t ∈ Set.Ioo (-A) A, ∀ x : (space c).M, ∀ v w : TangentSpace (𝓡 n) x,
    Tendsto (fun i => pull c (σ i) t x v w) atTop (𝓝 ((g t).inner x v w))
  models : ∀ t ∈ Set.Ioo (-A) A, Models (g t) (fun i => pull c (σ i) t)
  riemann : ∀ t ∈ Set.Ioo (-A) A, ∀ x : (space c).M,
    Tendsto (fun i => rmNorm ((B.term (c.compactness.subseq (σ i))).metric t)
      ((maps c).map (σ i) x)) atTop (𝓝 (rmNorm (g t) x))
  tensor : ∀ t ∈ Set.Ioo (-A) A, ∀ x : (space c).M, ∀ v w z u : TangentSpace (𝓡 n) x,
    Tendsto (fun i => pullTensor c (σ i) t x v w z u) atTop (𝓝 (paperRm (g t) x v w z u))
  uniform : ∀ G : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M, Set.EqOn G g (Set.Ioo (-A) A) →
    ∀ K : Set (space c).M, IsCompact K → ∀ p : ℕ, ∀ u v : ℝ, Set.Icc u v ⊆ Set.Ioo (-A) A →
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t ∈ Set.Icc u v,
        Fields.Open.chartError (maps c) (σ k) G K p t < ε
  smooth : ∃ (C : Train J κ) (φ : ℕ → ℕ), StrictMono φ ∧
    (∀ i, C.time (φ i) = B.time (c.compactness.subseq (σ i)) ∧
          C.center (φ i) = B.center (c.compactness.subseq (σ i)) ∧
          C.term (φ i) = B.term (c.compactness.subseq (σ i))) ∧
    ∀ G : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M, Set.EqOn G g (Set.Ioo (-A) A) →
      ∀ hG : DifferentialGeometry.RicciFlow.IsSolutionOn
        ({metric := G} : SolutionFamily (I := 𝓡 n) (M := (space c).M)) (interval ha),
      ∃ H : SmoothCGHConverges (C.pointed ha) (flowOfMetric (interval ha) (space c) G hG) φ,
        ∀ k, H.spatial.maps.map k = (maps c).map (σ k)

theorem extract (ha : 0 < A) {τ : ℕ → ℕ} (ht : StrictMono τ) :
    ∃ S : Stage c ha, ∃ f : ℕ → ℕ, StrictMono f ∧ S.σ = τ ∘ f := by
  obtain ⟨N,hN⟩ := exists_nat_gt A
  let ψ := fun i : ℕ => τ (i + N)
  have hp : StrictMono ψ := fun _ _ hij => ht (Nat.add_lt_add_right hij N)
  let C := B.reindex (c.compactness.strictMono.comp hp)
  let d : CanonicalMetricCompactness (C.pointed ha).atZero := Initial.reindex c.toCanonicalMetricCompactness hp
  have hh := Fields.marked_of_canonical (X := C.pointed ha) d
    (show (0 : ℝ) ∈ Set.Ioo (-A) A from ⟨neg_neg_of_pos ha, ha⟩) rfl
    (C.complete ha) (C.bounded ha)
  obtain ⟨φ,hφ,g,hs,hz,hc,hm,hrm,htensor,hctl,hmodels,hd⟩ := hh
  obtain ⟨hsm,hmap⟩ := (hd g (Set.eqOn_refl _ _)).2 hs
  let D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    fun i => (maps c).partialDiffeomorph (ψ (φ i))
  let G : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M := g
  let _ : T2Space (TangentBundle (𝓡 n) (space c).M) := (space c).t2TangentBundle
  let _ : ConnectedSpace M := c.sourceConn
  let _ : ConnectedSpace (space c).M := c.targetConn
  have h0 : (0:ℝ) ∈ Set.Ioo (-A) A := ⟨neg_neg_of_pos ha,ha⟩
  have hbaseMaps : CloseAtZero (Z := (space c).M) C (G 0) (space c).basepoint D φ :=
    ⟨fun i => (maps c).basepoint_map (ψ (φ i)), fun K hK δ hδ => hctl 0 h0 K hK δ hδ⟩
  obtain ⟨hbase,hbd⟩ := Infinity.limit_scalar (Z := (space c).M) (g := G 0) (D := D) (φ := φ) C ⟨hc 0 h0⟩ (space c).basepoint hbaseMaps hφ
    (fun s x => metricScalarAt (G s) x) ha (by
      intro t ht x
      refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (hsm.scalar_converges t ht x)
      let f : (space c).M → M := hsm.spatial.maps.map i
      have hw : f = ⇑(D i) := hmap i
      change (C.term (φ i)).scalar t (f x) = (C.term (φ i)).scalar t (D i x)
      rw [hw])
  refine ⟨⟨ψ ∘ φ, hp.comp hφ, g, hs, hz, hc, ?_, hbase, hbd, ?_, ?_, ?_, ?_, ?_,
    C, φ, hφ, fun i => ⟨rfl,rfl,rfl⟩, ?_⟩, (fun i => φ i + N), ?_, rfl⟩
  · intro t ht
    change SliceNoncollapsed (show SmoothRiemannianMetric (𝓡 n) (space c).M from g t) κ
    refine Volume.pass _ ⟨hc t ht⟩ (fun i => (C.term (φ i)).metric t)
      (fun i => (C.window (φ i)).nc t) D ?_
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
  · exact fun _ _ hij => Nat.add_lt_add_right (hφ hij) N

end AtInfinity
end AncientKRF
