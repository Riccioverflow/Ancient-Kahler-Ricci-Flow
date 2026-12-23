import FullKRF.RealMixedSequence
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower

/-! # Uniform mixed convergence for every compact negative time interval -/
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

open RealBackward
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

/-- One sequence of smooth extensions on the pointed limit. On each compact
set it agrees locally with the prescribed pullbacks at every negative time.
The tensors are genuine time derivatives of the error. -/
def MixedBlowdown (c : Seed B) : Prop :=
  ∃ G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M,
    (∀ K : Set (space c).M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set (space c).M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (changeOfSpace c i).source ∧
        ∀ t < 0, ∀ x ∈ U, ∀ v w, (G i t).inner x v w = (B.T (index c i))⁻¹ *
          (F.S.metric (B.T (index c i) * t)).inner (RealBackward.compare c i x)
            (mfderiv (𝓡 n) (𝓡 n) (RealBackward.compare c i) x v)
            (mfderiv (𝓡 n) (𝓡 n) (RealBackward.compare c i) x w)) ∧
    ∀ a b : ℝ, a < b → b < 0 →
      ∃ D : ℕ → ℕ → ℝ → Tensor0SField (I := 𝓡 n) (M := (space c).M) (n := ∞) 2,
        (∀ i q t, t ∈ Icc a b → ∀ x : (space c).M,
          HasDerivWithinAt (fun s => D i q s x) (D i (q+1) t x) (Icc a b) t ∧
          D i q t x = iteratedDerivWithin q
            (fun s => metricTensorField (G i s) x - metricTensorField ((limit c).metric s) x)
            (Icc a b) t) ∧
        ∀ K : Set (space c).M, IsCompact K → ∀ r q : ℕ, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ x ∈ K,
            tensor02CovDerivNormWith (I := 𝓡 n) r (D i q t)
              ((limit c).metric t) ((limit c).metric t) x < ε

theorem mixed_blowdown (c : Seed B) : MixedBlowdown c := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let Φ := blowdownMaps c
  let R := (space c).metric
  have hs : SourceIsSigmaCompact Φ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) (Φ.source_open i)
  have ht : TargetIsSigmaCompact Φ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (M := M) (𝓡 n) (Φ.target_open i)
  obtain ⟨bf⟩ := nonempty_bumpFamily Φ
  let G := gSeqExt Φ R bf hs
  have hG := DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
    Φ R bf hs
  refine ⟨G,?_,?_⟩
  · intro K hK
    filter_upwards [hG K hK] with i hi
    obtain ⟨U,ho,hu,hsrc,hg⟩ := hi
    refine ⟨U,ho,hu,hsrc,?_⟩
    intro t _ x hx v w
    have h := hg t x hx v w
    change (G i t).inner x v w = ((B.term (index c i)).metric (t+1)).inner
      (RealBackward.compare c i x) (mfderiv (𝓡 n) (𝓡 n) (RealBackward.compare c i) x v)
        (mfderiv (𝓡 n) (𝓡 n) (RealBackward.compare c i) x w) at h
    rw [Train.term,F.dilate_metric,add_sub_cancel_right,scaleMetric_inner] at h
    exact h
  intro a b hab hb
  have ha : a - 1 < a := sub_lt_self _ one_pos
  have hslab : Icc (a-1) b ⊆ Iio (0:ℝ) := fun _ h => h.2.trans_lt hb
  have hreg : Ioo (a-1) b ⊆ Iio (0:ℝ) := fun _ h => h.2.trans hb
  obtain ⟨A,hA₀,hA⟩ := exists_pointed_extension_time_jets_on_closed_window
    Φ R bf hs ht ha hab hslab hreg
  obtain ⟨C,hC₀,hC⟩ := exists_closedWindow_metric_time_fields (limit c)
    (full c).solution ha hab hslab hreg
  let D := fun (i q : ℕ) (t : ℝ) => A i q t - C q t
  have step (i q : ℕ) (t : ℝ) (h : t ∈ Icc a b) (x : (space c).M) :
      HasDerivWithinAt (fun s => D i q s x) (D i (q+1) t x) (Icc a b) t :=
    (hA i q t h x).sub (hC q t h x).2
  refine ⟨D,?_,?_⟩
  · intro i q t h x
    refine ⟨step i q t h x,?_⟩
    apply (DifferentialGeometry.Analysis.iteratedDerivWithin_eq_of_hasDerivWithinAt
      (uniqueDiffOn_Icc hab) _ (fun j s => D i j s x)
      (fun j s h => step i j s h x) _ q h).symm
    intro s _
    simp only [D,hA₀,hC₀]
    rfl
  intro K hK r q ε he
  obtain ⟨N,hN⟩ := pointed_error_jets_uniform_on_compact_closedWindow Φ (limit c)
    (full c).solution ha hab hslab hreg hslab hreg G hG A C hA₀ hC₀ hA
    (fun j s h x => (hC j s h x).2) isCompact_Icc (Subset.rfl : Icc a b ⊆ Icc a b)
    (fun x i j _ hQ hQt m _ hη =>
      DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartGram_jets_uniform_of_metric_convergence
        G (limit c).metric R (blowdown_spatial c bf hs (a := a) hb) x i j hQ hQt m hη)
    K hK r q _ (half_pos he)
  filter_upwards [eventually_ge_atTop N] with i hi t h x hx
  exact (hN i hi t h x hx).trans_lt (half_lt_self he)

end Paper
end AncientKRF
end
