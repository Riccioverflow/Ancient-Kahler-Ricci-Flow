import KRFRank.HorizontalSupport
import KRFRank.ShiftTest

/-! # A maximum principle for quadratic tests with an arbitrary smooth scalar term -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
variable {m : ℝ}

local notation "Fn" => C^∞⟮I,M;ℝ⟯

structure HorizontalSet (g : SmoothRiemannianMetric I M) (S : Set TM) : Prop where
  compact : IsCompact S
  unit : S ⊆ unitVectors g
  nonempty : S.Nonempty
  test : ∀ p ∈ S, ∀ (B : B₂) (f : Fn), ∃ q ∈ S, formOn B p - f p.proj ≤ formOn B q - f q.proj ∧
    ∀ w, metricNabla0S g B q.proj (vec3 w q.2 q.2) = mvfderiv (I := I) (f : M → ℝ) q.proj w

variable [CompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem Einstein.horizontal (he : Einstein g l) (hl : 0 < l)
    (hk : IsKahler g J) (hb : ∀ y, BKAt g J y) (hH : Continuous (holOn g J))
    (hm : ∀ p ∈ unitVectors g, holOn g J p ≤ m)
    (hn : (maxDirections g J m).Nonempty) : HorizontalSet g (maxDirections g J m) := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  refine ⟨(compact_unitVectors g).inter_right (isClosed_eq hH continuous_const),
    inter_subset_left,hn,?_⟩
  intro p hp B f
  obtain ⟨q,hq,hh,hD⟩ := he.horizontal_support hl hk hb hH hm hp (shiftTest g B f)
  refine ⟨q,hq,?_,fun w => ?_⟩
  · unfold formOn at hh ⊢
    rw [shift_value B f (show g.inner p.proj p.2 p.2 = 1 from hp.1),
      shift_value B f (show g.inner q.proj q.2 q.2 = 1 from hq.1)] at hh
    exact hh
  have hz := hD w
  rw [shift_derivative hk hc B f (show g.inner q.proj q.2 q.2 = 1 from hq.1)] at hz
  exact sub_eq_zero.mp hz

variable [Nonempty M] [SigmaCompactSpace M] {F : AncientFlow I M}

theorem Einstein.horizontal_maximum {t : ℝ} (ht : t ≤ 0)
    (he : Einstein (F.S.metric t) l) (hl : 0 < l) (hk : F.Kahler J) (hb : F.HasBK J) :
    ∃ m, HorizontalSet (F.S.metric t) (maxDirections (F.S.metric t) J m) ∧
      ∀ p ∈ unitVectors (F.S.metric t), holOn (F.S.metric t) J p ≤ m := by
  obtain ⟨x,u,hu,hm⟩ := hol_max_general hk ht
  let p : TM := ⟨x,u⟩
  let a := holOn (F.S.metric t) J p
  have h₀ : ∀ q ∈ unitVectors (F.S.metric t), holOn (F.S.metric t) J q ≤ a :=
    fun q hq => hm _ _ hq
  exact ⟨a,he.horizontal hl (hk t ht) (hb t ht) (hol_continuous hk ht) h₀
    ⟨p,hu,rfl⟩,h₀⟩


end AncientKRF.TwoPlanes
end
