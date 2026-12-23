import KRFRank.Uniform
import KRFRank.Balls
import KRFPropagation.Terminal

/-! # The compactness dichotomy in units of the scalar curvature -/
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
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence



/-- Ricci pinching at one spacetime point. -/
def Pinched (F : AncientFlow (𝓡 n) M) (y : M) (T a : ℝ) : Prop :=
  ∀ v : TangentSpace (𝓡 n) y, a * F.S.scalar (-T) y * (F.S.metric (-T)).inner y v v ≤
    ricciTensor (F.S.metric (-T)) y v v

/-- Compact solutions are uniformly Ricci pinched sufficiently far back. -/
theorem uniform_pinching [CompactSpace M] (h : F.KappaSolution J κ) :
    ∃ a > (0:ℝ), ∀ᶠ T in atTop, ∀ y, Pinched F y T a := by
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay h.typeI
  obtain ⟨b,hb,hl⟩ := uniform_scaled_lower h
  refine ⟨b / K^2,by positivity,?_⟩
  filter_upwards [hl,eventually_gt_atTop (0:ℝ)] with T hT ht y v
  have hn := neg_nonpos.mpr ht.le
  have hu := k (-T) hn y
  rw [Propagation.clock_sq hn,sub_neg_eq_add] at hu
  have he := (le_div_iff₀ (by positivity)).mp hu
  have hh : T * F.S.scalar (-T) y ≤ K^2 := by linarith only [he,(h.curvature hn y).1]
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ b / K^2 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hm
  apply (mul_le_mul_iff_right₀ ht).mp
  refine le_trans ?_ (hT y v)
  rw [← mul_assoc,← mul_assoc,mul_comm T (b/K^2),mul_assoc (b/K^2)]
  exact mul_le_mul_of_nonneg_right hm (metric_inner_self_nonneg _ _ _)

/-- In the nonflat case a positive lower bound relative to the scalar
curvature on any unbounded sequence at just one fixed point implies compactness. -/
theorem compact_iff_pinched (h : F.KappaSolution J κ) (p : M)
    {s : ℝ} (hs : s ≤ 0) {x : M} (hx : metricRm04At (F.S.metric s) x ≠ 0) :
    CompactSpace M ↔ ∃ a > (0:ℝ), ∃ᶠ T in atTop, Pinched F p T a := by
  constructor
  · intro _
    obtain ⟨a,ha,hl⟩ := uniform_pinching h
    exact ⟨a,ha,(hl.mono fun _ hi => hi p).frequently⟩
  rintro ⟨a,ha,hf⟩
  have hd : 2 ≤ n := by simpa using nonsmall hx
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨d,hd',hl⟩ := fixed_lower h hs hx
  apply compact_of_frequent_lower h p (mul_pos ha hd')
  refine (hf.and_eventually ((hl p).and (eventually_gt_atTop (0:ℝ)))).mono ?_
  rintro T ⟨hT,hu,ht⟩ v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hT v) ht.le)
  rw [← mul_assoc T,← mul_assoc T,mul_comm T a,mul_assoc a T]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha.le)
    (metric_inner_self_nonneg _ _ _)

/-- A positive scalar scale coexists with uniformly small relative Ricci
curvature on two-dimensional subspaces, everywhere on expanding balls. -/
theorem relative_degeneration (h : F.KappaSolution J κ) (hc : ¬ CompactSpace M)
    {s : ℝ} (hs : s ≤ 0) {x : M} (hx : metricRm04At (F.S.metric s) x ≠ 0) :
    ∃ p : M, ∀ R : ℝ, 0 ≤ R → ∃ d > (0:ℝ), ∀ a > (0:ℝ),
      ∀ᶠ T in atTop, ∀ y, Harnack.Height.radius F.S y 0 p ≤ R * Real.sqrt T →
        d ≤ T * F.S.scalar (-T) y ∧
        ∃ S : Submodule ℝ (TangentSpace (𝓡 n) y), 2 ≤ Module.finrank ℝ S ∧
          ∀ v ∈ S, v ≠ 0 → ricciTensor (F.S.metric (-T)) y v v <
            a * F.S.scalar (-T) y * (F.S.metric (-T)).inner y v v := by
  have hd : 2 ≤ n := by simpa using nonsmall hx
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  obtain ⟨p,hp⟩ := terminal_lower h hs hx
  refine ⟨p,fun R hR => ?_⟩
  obtain ⟨d,hd',hl⟩ := hp R hR
  refine ⟨d,hd',fun a ha => ?_⟩
  filter_upwards [hl,degenerates_on_terminal_balls h hc p R (mul_pos ha hd'),
    eventually_gt_atTop (0:ℝ)] with T hT hT' ht y hy
  have hu := hT y hy
  obtain ⟨S,hS,hb⟩ := hT' y hy
  refine ⟨hu,S,hS,fun v hv hv' => ?_⟩
  apply (mul_lt_mul_iff_right₀ ht).mp
  refine (hb v hv hv').trans_le ?_
  rw [← mul_assoc T,← mul_assoc T,mul_comm T a,mul_assoc a T]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha.le)
    (metric_inner_self_nonneg _ _ _)

end Backward
end AncientKRF
end
