import KRFRank.TestContact
import KRFRank.RicciMaxHessian

/-! # Horizontal derivatives of an exponential test along a parallel field -/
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

open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {C b t r ε K : ℝ}

theorem AtSecond.compare_boost {f a : ℝ → ℝ} {p q d : ℝ}
    (hf : AtSecond f p) (ha : AtSecond a q) (hd : HasDerivAt a d 0)
    (hm : IsLocalMin (fun s => f s - ε*boost K b (a s)) 0) :
    ε*slope K b (a 0)*(q+K*d^2) ≤ p := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := ha
  have h : AtSecond (fun s => f s - ε*boost K b (a s))
      (p - ε*slope K b (a 0)*(q+K*d^2)) := by
    refine ⟨fun s => u s - ε * (boost K b (a s) * (K*v s)),?_,?_⟩
    · filter_upwards [hu,hv] with s hs ht
      exact hs.sub (((((ht.sub_const b).const_mul K).exp).const_mul ε))
    have he := hu'.sub (((((hd.sub_const b).const_mul K).exp).mul
      (hv'.const_mul K)).const_mul ε)
    refine he.congr_deriv ?_
    rw [hv.self_of_nhds.unique hd]
    unfold slope boost
    ring
  exact sub_nonneg.mp (h.nonneg hm)

omit [BoundarylessManifold I M] in
theorem TestContact.along (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (hk : IsKahler g J) {a : TangentSpace I (γ 0)} (h : TestContact g J B a ε K b) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    ε*slope K b (formAt B (γ 0) a a) * (
      metricNabla0S g (metricNabla0S g B) (γ 0) (metricTraceInput (I := I) w w (vec2 a a)) +
        K * (metricNabla0S g B (γ 0) (vec3 w a a))^2) ≤
      lineHessian g J (γ 0) a a w := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  have hp : transported g J γ U := hU.mono fun _ h => ⟨h.1,h.2.1⟩
  have d := line_second hγ hgeo hp hp
  let V : Fin 2 → ∀ t, TangentSpace I (γ t) := fun _ => U
  have hV : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Stationary g γ (V i) t :=
    hU.mono (fun _ ht _ => ht.1)
  have dd := stationary_second_two B hγ hgeo V hV
  have dh := stationary_derivative B hγ V hV.self_of_nhds
  let w := mfderiv Iᵣ I γ 0 (1:ℝ)
  have hv (t) : (fun i => V i t) = vec2 (I := I) (U t) (U t) := by
    funext i; fin_cases i <;> rfl
  have hd : Fin.cons w (vec2 (I := I) a a) = vec3 (I := I) w a a := by
    funext i; fin_cases i <;> rfl
  simp only [hv,hu] at dd dh d
  rw [hd] at dh
  have hl : IsLocalMin (fun t => alongLine g J γ U U t -
      ε*boost K b (B (γ t) (vec2 (U t) (U t)))) 0 := by
    filter_upwards [hU] with t ht
    have hb := h.upper _ _ (ht.2.2.trans h.unit)
    simp only [alongLine,hu,formAt_apply,bisec,paperRm,metricRm04StandardAt_apply,
      metricRm04_apply] at hb ⊢
    linarith only [hb]
  have he := d.compare_boost dd dh hl
  rw [hu] at he
  exact he


end AncientKRF.TwoPlanes
end
