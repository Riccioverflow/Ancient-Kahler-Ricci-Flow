import KRFRank.PairSecond

/-! # The horizontal second derivative at an extremizing test -/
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

open DifferentialGeometry.Geometry.Geodesic.Equation

def lineHessian (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (u v w : TangentSpace I x) : ℝ :=
  metricNabla0S g (metricNabla0S g (metricRm04 g)) x
    (metricTraceInput (I := I) w w (vec4 u (J x u) v (J x v)))

def alongLine (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (γ : ℝ → M) (U V : ∀ s, TangentSpace I (γ s)) (t : ℝ) : ℝ :=
  metricRm04 g (γ t) (vec4 (U t) (J (γ t) (U t)) (V t) (J (γ t) (V t)))

def transported (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (γ : ℝ → M) (U : ∀ s, TangentSpace I (γ s)) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ U t ∧
    Stationary g γ (fun s => J (γ s) (U s)) t

omit [BoundarylessManifold I M] in
theorem line_second (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    {U V : ∀ s, TangentSpace I (γ s)} (hU : transported g J γ U) (hV : transported g J γ V) :
    AtSecond (alongLine g J γ U V)
      (lineHessian g J (γ 0) (U 0) (V 0) (mfderiv Iᵣ I γ 0 (1:ℝ))) := by
  let W : Fin 4 → ∀ s, TangentSpace I (γ s) :=
    ![U,fun s => J (γ s) (U s),V,fun s => J (γ s) (V s)]
  have hv (s) : vec4 (I := I) (U s) (J (γ s) (U s)) (V s) (J (γ s) (V s)) =
      fun i => W i s := by funext i; fin_cases i <;> rfl
  have hd : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, Stationary g γ (W i) s := by
    filter_upwards [hU,hV] with s hs ht
    intro i
    fin_cases i
    · exact hs.1
    · exact hs.2
    · exact ht.1
    · exact ht.2
  unfold alongLine lineHessian
  simp only [hv]
  exact stationary_second (metricRm04 g) hγ hgeo W hd

omit [BoundarylessManifold I M] in
theorem hessian_geodesic (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (a b : TangentSpace I (γ 0)) {c : ℝ} (hw : weight g (γ 0) a b = 1)
    (hm : onPair J (γ 0) a b (metricRm04 g (γ 0)) = c)
    (hb : ∀ y : M, ∀ z w, onPair J y z w (metricRm04 g y) ≤ c * weight g y z w ^ 2) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    lineHessian g J (γ 0) a a w + lineHessian g J (γ 0) b b w -
      2 * lineHessian g J (γ 0) a b w ≤ 0 := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  obtain ⟨V,hv,hV⟩ := line_transport hk hγ b
  have hp : transported g J γ U := hU.mono fun t h => ⟨h.1,h.2.1⟩
  have hq : transported g J γ V := hV.mono fun t h => ⟨h.1,h.2.1⟩
  have d := (line_second hγ hgeo hp hp).combine (line_second hγ hgeo hq hq)
    (line_second hγ hgeo hp hq)
  rw [hu,hv] at d
  apply d.nonpos
  change ∀ᶠ t in 𝓝 (0:ℝ), onPair J (γ t) (U t) (V t) (metricRm04 g (γ t)) ≤
    onPair J (γ 0) (U 0) (V 0) (metricRm04 g (γ 0))
  filter_upwards [hU,hV] with t ht ht'
  refine (hb _ _ _).trans_eq ?_
  unfold weight at hw ⊢
  rw [ht.2.2,ht'.2.2,hw,one_pow,mul_one,hu,hv,hm]

end AncientKRF.TwoPlanes
end
