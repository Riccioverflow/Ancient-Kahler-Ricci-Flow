import FullKRF.ForwardSamples
import FullKRF.Tensors

/-! # Smooth convergence with a fixed choice of spatial maps at all times -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace Forward
variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Samples n M}
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Compactness.Fields

def Samples.pointed (B : Samples n M) : PointedFlowSeq.{u} (𝓡 n) :=
  ⟨RealTimeInterval.infiniteClosed 0 0 le_rfl,
    fun i => { M := M, basepoint := B.point i, S := (B.flow i).S,
               isSolution := (B.flow i).onPast }⟩

namespace Extract
variable (c : Extract B)

def index (i : ℕ) := c.f (c.ψ i)
def map (i : ℕ) : c.P.M → M := c.maps.map (c.ψ i)
def chart (i : ℕ) : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M M ∞ :=
  c.maps.partialDiffeomorph (c.ψ i)

theorem increasing : StrictMono c.index := c.mono.comp c.strict

theorem center (i : ℕ) : c.map i c.P.basepoint = B.point (c.index i) :=
  c.maps.basepoint_map (c.ψ i)

def pulled (t : ℝ) (i : ℕ) (x : c.P.M) (v w : TangentSpace (𝓡 n) x) :=
  ((B.flow (c.index i)).S.metric t).inner (c.map i x)
    (mfderiv (𝓡 n) (𝓡 n) (c.map i) x v) (mfderiv (𝓡 n) (𝓡 n) (c.map i) x w)

theorem extension :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
        ∃ U : Set c.P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (c.chart i).source ∧
          ∀ t : ℝ, ∀ x ∈ U, ∀ v w, (G i t).inner x v w = c.pulled t i x v w := by
  let H : PointedCGHMaps B.pointed c.P c.f :=
    ⟨c.maps.partialDiffeomorph,c.maps.source_exhausts,c.maps.base_mem,c.maps.basepoint_map⟩
  exact exists_pointed_pullback_metric_extensions (H.compSubseq c.ψ c.strict)

def localMetric (k i : ℕ) (hi : c.N k ≤ c.ψ i) (t : ℝ) :=
  localPullMetric (((B.flow (c.index i)).S.metric t).restrictOpen (⊤ : Opens M))
    (c.φ k (c.ψ i) hi) (c.localMap k (c.ψ i) hi)

theorem local_inner (k i : ℕ) (hi : c.N k ≤ c.ψ i) (t : ℝ) (x : c.V k)
    (v w : TangentSpace (𝓡 n) x) :
    (c.localMetric k i hi t).inner x v w = c.pulled t i x v w := by
  have hf : c.φ k (c.ψ i) hi = fun z : c.V k => (⟨c.map i z,trivial⟩ : (⊤ : Opens M)) :=
    funext fun z => Subtype.ext (c.agree k (c.ψ i) hi z)
  have hd (a : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) (fun z : c.V k => (⟨c.map i z,trivial⟩ : (⊤ : Opens M))) x a =
        mfderiv (𝓡 n) (𝓡 n) (c.map i) x a := by
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (⊤ : Opens M)]
    have h₁ : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : c.V k → c.P.M) x :=
      (contMDiff_subtype_val (I := 𝓡 n) (U := c.V k) (n := ∞)).mdifferentiableAt (by decide)
    have h₂ : MDifferentiableAt (𝓡 n) (𝓡 n) (c.map i) (x : c.P.M) :=
      (c.chart i).mdifferentiableAt (by decide) (c.source k _ hi x.property)
    have hc := mfderiv_comp_apply x h₂ h₁ a
    simp only [mfderiv_subtype_val_apply] at hc
    exact hc
  unfold localMetric
  rw [localPullMetric_inner,hf,hd,hd]
  rfl

theorem exhaust (t : ℝ) (K : Set c.P.M) (hK : IsCompact K) :
    ∃ k : ℕ, K ⊆ c.V k ∧ -((k+1:ℕ):ℝ) ≤ t := by
  let : ConnectedSpace c.P.M := c.connected
  have hm : Monotone (fun j => (c.V j : Set c.P.M)) := by
    intro i j h
    change (c.V i : Set c.P.M) ⊆ c.V j
    rw [c.balls,c.balls]
    intro x hx
    simp only [riemannianBallOf,mem_ofPred_eq] at hx ⊢
    apply lt_of_lt_of_le hx
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hu : K ⊆ ⋃ j, (c.V j : Set c.P.M) := by
    intro x _
    have hfin := riemannianEDistOf_ne_top c.P.metric c.P.basepoint x
    obtain ⟨k,hk⟩ := exists_nat_gt (2 * (riemannianEDistOf c.P.metric c.P.basepoint x).toReal)
    apply mem_iUnion.mpr
    refine ⟨k,?_⟩
    rw [c.balls]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr (by push_cast; linarith)
  obtain ⟨k,hk⟩ := hK.elim_directed_cover _ (fun j => (c.V j).isOpen) hu hm.directed_le
  obtain ⟨j,hj⟩ := exists_nat_gt (-t)
  exact ⟨max k j,hk.trans (hm (le_max_left _ _)),by
    have hx : (j:ℝ) ≤ (max k j:ℕ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at hx ⊢
    linarith⟩

/-- On each compact set the extensions have exactly the same derivative norms
as the local convergence metrics once the set lies inside a comparison chart. -/
theorem smooth_slice {t : ℝ} (ht : t ≤ 0) : Models (c.S.metric t) (c.pulled t) := by
  obtain ⟨G,hG⟩ := c.extension
  refine ⟨fun i => G i t,?_,?_⟩
  · intro K hK p
    have hp : MetricCPConvergenceOn K p (fun i => G i t) (c.S.metric t) c.P.metric := by
      intro ε hε
      obtain ⟨k,hsub,hk⟩ := c.exhaust t K hK
      let : SigmaCompactSpace (c.V k) := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) (c.V k).isOpen)
      let : CompactSpace K := isCompact_iff_compactSpace.mp hK
      let T := Set.range (fun x : K => (⟨x,hsub x.property⟩ : c.V k))
      have hT : IsCompact T := isCompact_range
        (continuous_subtype_val.subtype_mk (fun x : K => hsub x.property))
      have him : Subtype.val '' T = K := by
        ext x
        constructor
        · rintro ⟨_,⟨y,rfl⟩,rfl⟩
          exact y.property
        · exact fun hx => ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩
      obtain ⟨j,hj⟩ := c.tends k T hT p ε hε
      apply eventually_atTop.mp
      filter_upwards [eventually_ge_atTop j,hG K hK] with i hi he
      obtain ⟨U,hU,hKU,_,heq⟩ := he
      obtain ⟨hsrc,hc⟩ := hj i hi
      have hh : metricDerivNormSupOn T p (c.localMetric k i hsrc t)
          ((c.S.metric t).restrictOpen (c.V k)) (c.P.metric.restrictOpen (c.V k)) < ε :=
        hc t ⟨hk,ht⟩
      have hcongr := supOn_congr_left T p ((G i t).restrictOpen (c.V k))
        (c.localMetric k i hsrc t) ((c.S.metric t).restrictOpen (c.V k))
        (c.P.metric.restrictOpen (c.V k)) (by
          intro x hx a _
          apply DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq
          have hxU := hKU (show (x : c.P.M) ∈ K by rw [← him]; exact mem_image_of_mem _ hx)
          filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
            (x := x) (hU.mem_nhds hxU)] with z hz
          intro v w
          rw [c.local_inner]
          exact heq t z hz v w)
      rw [← hcongr,DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen,him] at hh
      exact hh
    exact hp.change_reference hK _
  intro K hK
  filter_upwards [hG K hK] with i hi
  obtain ⟨U,hU,hk,_,he⟩ := hi
  exact ⟨U,hU,hk,he t⟩

theorem sources {K : Set c.P.M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, K ⊆ (c.chart i).source := by
  obtain ⟨N,hN⟩ := c.maps.source_subset hK
  exact c.strict.tendsto_atTop.eventually (eventually_atTop.mpr ⟨N,hN⟩)

theorem metrics (ht : t ≤ 0) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      MetricCInfConvergenceOnCompacts G (c.S.metric t) (c.S.metric t) ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop, ∃ U : Opens c.P.M, K ⊆ U ∧
        (U : Set c.P.M) ⊆ (c.chart i).source ∧
        ∀ x ∈ U, ∀ v w, (G i).inner x v w = c.pulled t i x v w := by
  obtain ⟨G,hG,hp⟩ := c.smooth_slice ht
  refine ⟨G,hG,fun K hK => ?_⟩
  filter_upwards [hp K hK,c.sources hK] with i hi hs
  obtain ⟨U,hU,hKU,he⟩ := hi
  exact ⟨⟨U ∩ (c.chart i).source,hU.inter (c.chart i).open_source⟩,
    Set.subset_inter hKU hs,inter_subset_right,fun x hx => he x hx.1⟩

theorem pull_converges (ht : t ≤ 0) (x : c.P.M) (u v : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => c.pulled t i x u v) atTop (𝓝 ((c.S.metric t).inner x u v)) := by
  obtain ⟨G,hG,hp⟩ := c.metrics ht
  refine ((hG {x} isCompact_singleton 0).tendsto_inner isCompact_singleton
    (mem_singleton x) u v).congr' ?_
  filter_upwards [hp {x} isCompact_singleton] with i hi
  obtain ⟨U,hU,_,he⟩ := hi
  exact he x (hU (mem_singleton x)) u v

theorem scalar_converges (ht : t ≤ 0) (x : c.P.M) :
    Tendsto (fun i => (B.flow (c.index i)).S.scalar t (c.map i x))
      atTop (𝓝 (c.S.scalar t x)) := by
  obtain ⟨G,hG,hp⟩ := c.metrics ht
  have h := (hG {x} isCompact_singleton 2).tendstoUniformlyOn_metricScalarAt isCompact_singleton
  refine (h.tendsto_at (mem_singleton x)).congr' ?_
  filter_upwards [hp {x} isCompact_singleton] with i hi
  obtain ⟨U,hU,hs,he⟩ := hi
  exact metricScalarAt_eq_of_partialDiffeomorph_inner (G i)
    ((B.flow (c.index i)).S.metric t) (c.chart i) U hs he (hU (mem_singleton x))

theorem tensor_limit (ht : t ≤ 0) (x : c.P.M) (v w z u : TangentSpace (𝓡 n) x) :
    Tendsto (fun i =>
      let D := mfderiv (𝓡 n) (𝓡 n) (c.map i) x
      paperRm ((B.flow (c.index i)).S.metric t) (c.map i x) (D v) (D w) (D z) (D u))
      atTop (𝓝 (paperRm (c.S.metric t) x v w z u)) := by
  obtain ⟨G,hG,hp⟩ := c.metrics ht
  have hc := (hG {x} isCompact_singleton 2).tendsto_metricRm04StandardAt
    isCompact_singleton (mem_singleton x) v w z u
  refine hc.neg.congr' ?_
  filter_upwards [hp {x} isCompact_singleton] with i hi
  obtain ⟨U,hU,hs,he⟩ := hi
  exact congrArg Neg.neg (tensor_local_pullback (G i) ((B.flow (c.index i)).S.metric t)
    (c.chart i) U hs he ⟨x,hU (mem_singleton x)⟩ v w z u)

end Extract

end Forward

end Paper
end AncientKRF
end
