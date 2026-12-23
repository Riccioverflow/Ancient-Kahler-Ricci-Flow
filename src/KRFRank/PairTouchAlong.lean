import KRFRank.PairTouch
import KRFRank.ShiftTest
import KRFRank.SectionSecond

/-! # Testing the bisectional minimum on a geodesic with two parallel fields -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

variable {f : C^∞⟮I,M;ℝ⟯}

open DifferentialGeometry.Analysis.Calculus

theorem AtSecond.neg {a : ℝ → ℝ} {d : ℝ} (ha : AtSecond a d) : AtSecond (-a) (-d) := by
  obtain ⟨p,hp,hd⟩ := ha
  exact ⟨-p,hp.mono (fun _ ht => ht.neg),hd.neg⟩

theorem boost_shift (K b a c : ℝ) : boost K (b+c) a = boost K b (a-c) := by
  unfold boost
  rw [show a - (b+c) = a-c-b by ring]

omit [BoundarylessManifold I M] in
theorem PairTouch.along (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (hk : IsKahler g J) {a z : TangentSpace I (γ 0)} (h : PairTouch g J B f a z ε K b) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    ε*slope K (b+f (γ 0)) (formAt B (γ 0) a z) * (
      metricNabla0S g (metricNabla0S g B) (γ 0) (metricTraceInput (I := I) w w (vec2 a z)) -
        hessFun g f (γ 0) w w +
        K * (metricNabla0S g B (γ 0) (vec3 w a z) - mvfderiv (I := I) (f : M → ℝ) (γ 0) w)^2) ≤
      -lineHessian g J (γ 0) a z w := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  obtain ⟨V,hv,hV⟩ := line_transport hk hγ z
  have hp : transported g J γ U := hU.mono fun _ h => ⟨h.1,h.2.1⟩
  have hq : transported g J γ V := hV.mono fun _ h => ⟨h.1,h.2.1⟩
  have d := (line_second hγ hgeo hp hq).neg
  let Z : Fin 2 → ∀ t, TangentSpace I (γ t) := ![U,V]
  have hZ : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Stationary g γ (Z i) t := by
    filter_upwards [hU,hV] with s hs ht
    intro i
    fin_cases i
    · exact hs.1
    · exact ht.1
  have dd := stationary_second_two B hγ hgeo Z hZ
  have dh := stationary_derivative B hγ Z hZ.self_of_nhds
  let w := mfderiv Iᵣ I γ 0 (1:ℝ)
  have hz (t) : (fun i => Z i t) = vec2 (I := I) (U t) (V t) := by
    funext i; fin_cases i <;> rfl
  have hd : Fin.cons w (vec2 (I := I) a z) = vec3 (I := I) w a z := by
    funext i; fin_cases i <;> rfl
  simp only [hz,hu,hv] at dd dh d
  rw [hd] at dh
  have df := hasDerivAt_comp_mfderiv_along I f γ 0
    (f.contMDiff.mdifferentiable (by simp) _) (hγ.mdifferentiable (by simp) _)
  have hl : IsLocalMin (fun s => (-alongLine g J γ U V) s -
      ε*boost K b (B (γ s) (vec2 (U s) (V s)) - f (γ s))) 0 := by
    filter_upwards [hU,hV] with s hs ht
    have hw : weight g (γ s) (U s) (V s) = 1 := by
      unfold weight
      rw [hs.2.2,ht.2.2]
      exact h.unit
    have hb := h.upper _ _ _ (zero_lt_one.trans_eq hw.symm)
    simp only [pairObjective,pairTest,h.unit,hw,one_pow,div_one,boost_shift,formAt_apply] at hb
    simp only [Pi.neg_apply,alongLine,hu,hv]
    linarith only [hb]
  have he := d.compare_boost (dd.add (function_second hγ hgeo f.contMDiff).neg)
    (dh.add df.neg) (b := b) (ε := ε) (K := K) hl
  simp only [hu,hv,Pi.neg_apply,Function.comp_apply,← sub_eq_add_neg] at he
  rw [slope,boost_shift,formAt_apply]
  exact he


end AncientKRF.TwoPlanes
end
