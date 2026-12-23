import FullKRF.RealDilation

/-! # A single marked subsequence on all compact time windows

The finite-window construction and nested extraction adapt H03
KRFBackward.Stage, Diagonal, Global and Convergence to real Type-I flows. -/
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

set_option maxHeartbeats 1800000
universe u
namespace AncientKRF
namespace RealBackward
open scoped Eternal
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  (B : Train F κ)

def Train.reindex {τ : ℕ → ℕ} (ht : StrictMono τ) : Train F κ :=
  ⟨B.sol,B.decay,B.T ∘ τ,fun i => B.pos (τ i), B.large.comp ht.tendsto_atTop,B.p ∘ τ,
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
  smooth : ∃ (C : Train F κ) (φ : ℕ → ℕ), StrictMono φ ∧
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

def radius (j : ℕ) : ℝ := (j : ℝ) + 1

theorem positive (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem covers (t : ℝ) (ht : t < 1) : ∃ j, t ∈ Set.Ioo (-radius j) 1 := by
  obtain ⟨j,hj⟩ := exists_nat_gt |t|
  exact ⟨j, (abs_lt.mp (hj.trans (lt_add_one _))).1, ht⟩

def row : (j : ℕ) → Stage c (positive j)
  | 0 => (extract c (positive 0) strictMono_id).choose
  | j+1 => (extract c (positive (j+1)) (row j).mono).choose

theorem step (j : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (row c (j+1)).σ = (row c j).σ ∘ f := by
  rw [row]
  exact (extract c (positive (j+1)) (row c j).mono).choose_spec

def diag (i : ℕ) : ℕ := (row c i).σ i

theorem diag_mono : StrictMono (diag c) := by
  apply strictMono_nat_of_lt_succ
  intro j
  obtain ⟨f,hf,he⟩ := step c j
  unfold diag
  rw [he]
  exact (row c j).mono (Nat.lt_of_succ_le (hf.id_le (j+1)))

theorem nested {j k : ℕ} (h : j ≤ k) (i : ℕ) :
    ∃ l, (row c k).σ i = (row c j).σ l := by
  induction k, h using Nat.le_induction generalizing i with
  | base => exact ⟨i,rfl⟩
  | succ k _ ih =>
    obtain ⟨f,_,he⟩ := step c k
    rw [he]
    exact ih (f i)

theorem factor (j : ℕ) : ∃ f : ℕ → ℕ, StrictMono f ∧
    ∀ i, diag c (i + j) = (row c j).σ (f i) := by
  choose f hf using fun i => nested c (Nat.le_add_left j i) (i+j)
  refine ⟨f,?_,hf⟩
  intro i k hik
  apply (row c j).mono.lt_iff_lt.mp
  rw [← hf i, ← hf k]
  exact diag_mono c (Nat.add_lt_add_right hik j)

theorem diag_converges (j : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-radius j) 1)
    (x : (space c).M) (v w : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => pull c (diag c i) t x v w) atTop
      (𝓝 (((row c j).g t).inner x v w)) := by
  obtain ⟨f,hf,he⟩ := factor c j
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_)
    (((row c j).conv t ht x v w).comp hf.tendsto_atTop)
  change pull c ((row c j).σ (f i)) t x v w = pull c (diag c (i+j)) t x v w
  rw [he]

/-- Equality on overlaps uses the Hausdorff property of the real numbers.
Both limits use exactly the same pullback of the same original metric. -/
theorem agree {j k : ℕ} {t : ℝ}
    (hj : t ∈ Set.Ioo (-radius j) 1) (hk : t ∈ Set.Ioo (-radius k) 1) :
    (row c j).g t = (row c k).g t := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact tendsto_nhds_unique (diag_converges c j t hj x v w) (diag_converges c k t hk x v w)

def metric (t : ℝ) : SmoothRiemannianMetric (𝓡 n) (space c).M :=
  if ht : t < 1 then (row c (covers t ht).choose).g t else (space c).metric

theorem metric_eq (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-radius j) 1) :
    metric c t = (row c j).g t := by
  rw [metric,dite_eq_left ht.2]
  exact agree c (covers t ht.2).choose_spec ht

def family : SolutionFamily (I := 𝓡 n) (M := (space c).M) := ⟨metric c⟩

theorem solves_window (j : ℕ) :
    DifferentialGeometry.RicciFlow.IsSolutionOn (family c) (window (positive j)) :=
  (row c j).sol.congr_metric (h := metric c) (fun _ ht => (metric_eq c j ht).symm)

theorem solves :
    DifferentialGeometry.RicciFlow.IsSolutionOn (family c) (RealTimeInterval.infiniteOpen 1 0 zero_lt_one) := by
  apply DifferentialGeometry.RicciFlow.isSolutionOn_of_local_time_restrictions
  intro t ht
  obtain ⟨j,hj⟩ := covers t ht
  exact ⟨Set.Ioo (-radius j) 1, isOpen_Ioo, hj, window (positive j),
    Set.inter_subset_right, Set.inter_subset_right, solves_window c j⟩

def flow : PointedFlowData.{u} (I := 𝓡 n) (RealTimeInterval.infiniteOpen 1 0 zero_lt_one) :=
  flowOfMetric _ (space c) (metric c) (solves c)

theorem initial : metric c 0 = (space c).metric :=
  (metric_eq c 0 ⟨neg_neg_of_pos (positive 0),zero_lt_one⟩).trans (row c 0).zero

theorem complete (t : ℝ) (ht : t < 1) : MetricComplete ((flow c).atTime t) := by
  obtain ⟨j,hj⟩ := covers t ht
  change MetricComplete ({space c with metric := metric c t} : PointedRiemannianManifold (I := 𝓡 n))
  rw [metric_eq c j hj]
  exact (row c j).complete t hj

theorem noncollapsed (t : ℝ) (ht : t < 1) : SliceNoncollapsed (metric c t) κ := by
  obtain ⟨j,hj⟩ := covers t ht
  rw [metric_eq c j hj]
  exact (row c j).nc t hj

theorem scalar_bounds (t : ℝ) (ht : t < 1) (x : (flow c).M) :
    Blowups.scalar (flow c) t x ∈ Set.Icc (0:ℝ) ((n:ℝ)^2 * (B.C / (1-t))) := by
  obtain ⟨j,hj⟩ := covers t ht
  change metricScalarAt (metric c t) x ∈ Set.Icc (0:ℝ) ((n:ℝ)^2 * (B.C / (1-t)))
  rw [metric_eq c j hj]
  exact (row c j).bounds t hj x

theorem pull_converges (t : ℝ) (ht : t < 1) (x : (space c).M) (v w : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => pull c (diag c i) t x v w) atTop (𝓝 ((metric c t).inner x v w)) := by
  obtain ⟨j,hj⟩ := covers t ht
  rw [metric_eq c j hj]
  exact diag_converges c j t hj x v w

def index : ℕ → ℕ := c.compactness.subseq ∘ diag c

theorem increasing : StrictMono (index c) := c.compactness.strictMono.comp (diag_mono c)

def compare (i : ℕ) : (space c).M → M := (maps c).map (diag c i)

theorem centered (i : ℕ) : compare c i (space c).basepoint = B.p (index c i) :=
  (maps c).basepoint_map (diag c i)

def onWindow (j : ℕ) : PointedFlowData.{u} (I := 𝓡 n) (window (positive j)) :=
  flowOfMetric _ (space c) (metric c) (solves_window c j)

/-- Starting at term j of the diagonal already suffices for the window
(−(j+1),1). The additional index function only describes where those
exact terms appear in a flow sequence with the required time domain. -/
def SmoothTail (j : ℕ) : Prop :=
  ∃ (C : Train F κ) (φ : ℕ → ℕ), StrictMono φ ∧
    ∃ H : SmoothCGHConverges (C.pointed (positive j)) (onWindow c j) φ,
      ∀ i, C.T (φ i) = B.T (index c (i+j)) ∧
           C.p (φ i) = B.p (index c (i+j)) ∧
           C.term (φ i) = B.term (index c (i+j)) ∧
           H.spatial.maps.map i = compare c (i+j)

theorem smooth_tail (j : ℕ) : SmoothTail c j := by
  obtain ⟨C,φ,hφ,hmatch,hsm⟩ := (row c j).smooth
  obtain ⟨H,hmap⟩ := hsm (metric c) (fun _ ht => metric_eq c j ht) (solves_window c j)
  obtain ⟨f,hf,he⟩ := factor c j
  refine ⟨C,φ ∘ f,hφ.comp hf,Eternal.along H hf,?_⟩
  intro i
  unfold index compare
  simp only [Function.comp_apply, he]
  refine ⟨(hmatch (f i)).1,(hmatch (f i)).2.1,(hmatch (f i)).2.2,?_⟩
  have h : ∀ a b : ℕ, a = b → ((maps c).map a : (space c).M → M) = ((maps c).map b : (space c).M → M) := by
    rintro a b rfl
    rfl
  exact (hmap (f i)).trans (h _ _ (he i).symm)

/-- Uniform convergence in every spatial derivative order on compact
space-time cylinders, expressed directly in terms of the common maps. -/
def SmoothOnCompacts : Prop :=
  ∀ K : Set (space c).M, IsCompact K → ∀ p : ℕ, ∀ a b : ℝ, b < 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, K ⊆ (maps c).source (diag c i) ∧
      ∀ t ∈ Set.Icc a b, Fields.Open.chartError (maps c) (diag c i) (metric c) K p t < ε

theorem smooth_on_compacts : SmoothOnCompacts c := by
  intro K hK p a b hb ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (max (-a) b)
  have hr : max (-a) b < radius j := hj.trans (lt_add_one _)
  have h1 := (max_lt_iff.mp hr).1
  have hsub : Set.Icc a b ⊆ Set.Ioo (-radius j) 1 :=
    fun t ht => ⟨lt_of_lt_of_le (neg_lt.mp h1) ht.1, lt_of_le_of_lt ht.2 hb⟩
  obtain ⟨N,hN⟩ := (row c j).uniform (metric c) (fun _ ht => metric_eq c j ht)
    K hK p a b hsub ε hε
  obtain ⟨U,hU⟩ := (maps c).source_subset hK
  obtain ⟨f,hf,he⟩ := factor c j
  filter_upwards [eventually_ge_atTop (N+j), eventually_ge_atTop U] with i hi hu
  refine ⟨hU _ (hu.trans ((diag_mono c).id_le i)),?_⟩
  have hdi : diag c i = (row c j).σ (f (i-j)) := by
    rw [← he, Nat.sub_add_cancel (by omega : j ≤ i)]
  rw [hdi]
  exact hN _ ((show N ≤ i-j by omega).trans (hf.id_le _))

end RealBackward
end AncientKRF
end
