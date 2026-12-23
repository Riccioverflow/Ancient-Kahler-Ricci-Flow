import KRFRank.TransverseRicci
import KRFRank.HolParallel

/-! # The complex line trace of the covariant curvature derivative -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [BoundarylessManifold I M] in
theorem rm_along_deriv (hγ : ContMDiff Iᵣ I ∞ γ)
    {A B Z W : ∀ t, TangentSpace I (γ t)} (ha : Stationary g γ A 0)
    (hb : Stationary g γ B 0) (hz : Stationary g γ Z 0) (hw : Stationary g γ W 0) :
    HasDerivAt (fun t => metricRm04 g (γ t) (vec4 (A t) (B t) (Z t) (W t)))
      (dRm g (γ 0) (mfderiv Iᵣ I γ 0 (1:ℝ)) (A 0) (B 0) (Z 0) (W 0)) 0 := by
  let V : Fin 4 → ∀ t, TangentSpace I (γ t) := ![A,B,Z,W]
  have hp (i : Fin 4) : Stationary g γ (V i) 0 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hz
    · exact hw
  have he (t : ℝ) : (fun i => V i t) = vec4 (I := I) (A t) (B t) (Z t) (W t) := by
    funext i; fin_cases i <;> rfl
  have hd := stationary_derivative (metricRm04 g) hγ V hp
  simp only [he] at hd
  exact hd

omit [BoundarylessManifold I M] in
theorem line_trace (hk : IsKahler g J) (x : M) (p a b : TangentSpace I x) :
    metricRm04 g x (vec4 p a b p) + metricRm04 g x (vec4 (J x p) a b (J x p)) =
      -metricRm04 g x (vec4 b (J x a) p (J x p)) := by
  have k := hk.identities x
  have hc := k.cyclic b (J x a) p (J x p)
  rw [k.last_invariant,k.skew (J x a) p,← k.moveJ p a b (J x p)] at hc
  have hq : paperRm g x p b a p = paperRm g x p a b p := by
    linarith only [k.pair p b a p,k.skew a p p b,k.pair p a p b,k.skew p b p a,k.pair b p p a]
  simp only [paperRm,metricRm04StandardAt_apply,metricRm04_apply] at hc hq ⊢
  linarith only [hc,hq]

omit [BoundarylessManifold I M] in
theorem line_trace_along (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ)
    (p a b : TangentSpace I (γ 0)) :
    let x := γ 0
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    dRm g x w p a b p + dRm g x w (J x p) a b (J x p) = -dRm g x w b (J x a) p (J x p) := by
  obtain ⟨P,hp,hP⟩ := line_transport hk hγ p
  obtain ⟨A,ha,hA⟩ := line_transport hk hγ a
  obtain ⟨B,hb,hB⟩ := line_transport hk hγ b
  obtain ⟨hp₀,hp₁,_⟩ := hP.self_of_nhds
  obtain ⟨ha₀,ha₁,_⟩ := hA.self_of_nhds
  have hb₀ := hB.self_of_nhds.1
  have h₁ := (rm_along_deriv hγ hp₀ ha₀ hb₀ hp₀).add (rm_along_deriv hγ hp₁ ha₀ hb₀ hp₁)
  have h₂ := (rm_along_deriv hγ hb₀ ha₁ hp₀ hp₁).neg
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => line_trace hk (γ t) (P t) (A t) (B t))))
  rw [hp,ha,hb] at he
  exact he

end AncientKRF.TwoPlanes
end
