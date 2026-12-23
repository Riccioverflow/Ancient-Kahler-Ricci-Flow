import KRFHeight.Calabi

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)]

/-- The time buffer at the right endpoint puts every possible contact at
an interior time for the distance support. The origin is arbitrary. -/
theorem exhaustion (h : EternalKappaSolution S J κ) (o : M) {a b : ℝ} :
    ∃ ρ K, Exhaustion S ρ K a b := by
  obtain ⟨K,_,hk⟩ := h.bounded
  let Λ := rate E K
  let T := b-a+1
  let D := Real.exp (Λ*T)
  let A := distanceCost (Module.finrank ℝ E : ℝ) Λ D
  have hc := scaled_cont h o a Λ
  have hd : 0 ≤ D := (Real.exp_pos _).le
  have ha : 0 ≤ A := distanceCost_nn (by positivity) hd
  have hΛ : 0 ≤ Λ := by unfold Λ rate; positivity
  refine ⟨height S o a Λ,cost D A,cost_nn _ ha,fun _ _ _ => one_le _,
    compact h o a b hΛ,fun _ _ => (profile_cont.comp hc).continuousAt,?_⟩
  intro t ht x
  rcases lt_or_ge (scaled S o a Λ t x) 1 with hlt|hge
  · exact ⟨_,low_support S D ha hlt (hc.continuousAt (x := (t,x)))⟩
  have ht0 := sub_pos.mpr ht.1
  have ht1 : t-a < T := by unfold T; linarith [ht.2]
  have hw := calabi h o a K hk ht0 ht1 x
  rw [sub_add_cancel] at hw
  obtain ⟨φ,hφ⟩ := hw hge
  exact ⟨_,high_support ha hge hφ⟩

/-- Finite-origin Kähler Harnack on the normalized complete eternal flow. -/
theorem finite {p : M}
    (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p) {a t : ℝ} (ht : a < t)
    (x : M) (w v : TangentSpace I x) :
    0 ≤ (blocks S (clock a t) (h.kahler t) x).pair (J x) w v := by
  obtain ⟨ρ,K,hρ⟩ := exhaustion h p (a := a) (b := t)
  exact Local.of_exhaustion h hp hρ ht x w v

end Harnack.Height
end AncientKRF
