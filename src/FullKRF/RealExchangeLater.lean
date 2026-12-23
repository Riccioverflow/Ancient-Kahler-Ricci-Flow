import KRFRank.FixedExchange
/-! # Isometries of the doubled solution propagate forward -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {J : TangentJ I M} {κ : ℝ}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open Rectangles
set_option backward.isDefEq.respectTransparency false

local notation "I₂" => ModelWithCorners.prod I I
local notation "D" => Module.finrank ℝ (E × E)

variable [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  {F : AncientFlow I M}

theorem AncientFlow.UniformCurvature.double_isometry (h : F.UniformCurvature)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (f : (M × M) ≃ₘ⟮I₂, I₂⟯ M × M)
    (hf : pullbackMetricCross ((F.S.metric a).prod (F.S.metric a)) f =
      (F.S.metric a).prod (F.S.metric a)) :
    pullbackMetricCross ((F.S.metric b).prod (F.S.metric b)) f =
      (F.S.metric b).prod (F.S.metric b) := by
  rcases hab.eq_or_lt with rfl | lt
  · exact hf
  let : NeZero (Module.finrank ℝ (E × E)) := by
    rw [Module.finrank_prod]
    exact ⟨by have := NeZero.ne (Module.finrank ℝ E); omega⟩
  obtain ⟨C,_,hC⟩ := h
  have hc := F.complete (a-1) (by linarith)
  exact RicciFlow.pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
    (F.S.prod F.S) (RicciFlow.isSolutionOn_prod F.S F.onPast F.S F.onPast)
    (sub_lt_self a one_pos) lt (fun _ ht => ht.2.trans hb)
    (fun _ ht => ht.2.trans_le hb) (hc.prod hc)
    (show 0 ≤ (Fintype.card (Fin 4 → Fin D) : ℝ) * (C+C)^2 by positivity)
    (fun t ht z => rm_doubled_bound _ (hC t (ht.2.trans hb)) z) f hf b ⟨lt.le,le_rfl⟩

section
universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] [T2Space X]
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) X}

namespace Rectangles
variable {m : X → X → X}

theorem RectangleLaw.uniform_later [NeZero n] [SigmaCompactSpace X] [ConnectedSpace X]
    {F : AncientFlow (𝓡 n) X} {a b : ℝ}
    (h : RectangleLaw m) (hs : F.UniformCurvature) (hab : a ≤ b) (hb : b ≤ 0)
    (hi : Rigid ((F.S.metric a).prod (F.S.metric a)) (exchange m)) :
    Rigid ((F.S.metric b).prod (F.S.metric b)) (exchange m) := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have he := hs.double_isometry hab hb (h.diffeo hi) (h.isometry hi)
  intro x
  refine ⟨(hi x).1,fun u v => ?_⟩
  have he' := congrArg (fun g => g.inner x u v) he
  rw [pullbackMetricCross_inner] at he'
  exact he'.symm


end Rectangles
end
end AncientKRF
end
