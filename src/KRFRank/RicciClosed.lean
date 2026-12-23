import KRFRank.RicciLine
import KRFSplitting.Eigen

/-! # The closed Ricci form identity in arbitrary positive complex dimension -/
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

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dRm_neg₂ (g : SmoothRiemannianMetric I M) (x : M)
    (w p a b z : TangentSpace I x) :
    dRm g x w p (-a) b z = -dRm g x w p a b z := by
  let V := vec5 (I := I) w p a b z
  have h₁ : Function.update V 2 (-a) = vec5 (I := I) w p (-a) b z := by
    funext i; fin_cases i <;> rfl
  have h₂ : Function.update V 2 a = V := by funext i; fin_cases i <;> rfl
  have h := (metricNabla0S g (metricRm04 g) x).toMultilinearMap.map_update_neg V 2 a
  rw [h₁,h₂] at h
  rw [dRm_eq_vec,dRm_eq_vec]
  exact h

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem line_trace_deriv (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (x : M) (w p a b : TangentSpace I x) :
    dRm g x w p a b p + dRm g x w (J x p) a b (J x p) = -dRm g x w b (J x a) p (J x p) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := I) g := fun z r =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z r
  let γ := intrinsicGeodesic g hE x w
  have h₀ : γ 0 = x := intrinsicGeodesic_zero g hE x w
  have hv : (mfderiv Iᵣ I γ 0 (1:ℝ) : E) = w := intrinsicGeodesic_mfderiv_zero g hE x w
  have h := line_trace_along hk (intrinsicGeodesic_contMDiff g hE x w) p a b
  let Q (y : M) (v : E) := dRm g y v p a b p + dRm g y v (J y p) a b (J y p)
  let R (y : M) (v : E) := -dRm g y v b (J y a) p (J y p)
  exact (congrArg₂ Q h₀ hv).symm.trans (h.trans (congrArg₂ R h₀ hv))

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField

omit [BoundarylessManifold I M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    [SigmaCompactSpace M] in
theorem dRic_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.Basis ι ℝ (TangentSpace I x))
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (w a b : TangentSpace I x) :
    dRic g x w a b = ∑ i, dRm g x w (f i) a b (f i) := by
  have hi := metricInverseInBasis_of_orthonormal g f hf
  have h := (Curvature.Metric.levi_civita_bianchi_trace_identities g f _ hi).2.2 w a b
  simp only [dRic,dRm_eq_vec]
  simp [identityInvMetric,diagonalInvMetric,ite_mul] at h
  exact h

omit [BoundarylessManifold I M] in
theorem dRic_complex (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Module.Basis ι ℝ (TangentSpace I x))
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (w a b : TangentSpace I x) :
    2 * dRic g x w a b = ∑ i, -dRm g x w b (J x a) (f i) (J x (f i)) := by
  let r := f.map (hk.linearEquiv x)
  have hr (i j : ι) : g.inner x (r i) (r j) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (hf i j)
  have he := congrArg₂ (· + ·) (dRic_frame f hf w a b) (dRic_frame r hr w a b)
  rw [← two_mul,← Finset.sum_add_distrib] at he
  exact he.trans (Finset.sum_congr rfl fun i _ => line_trace_deriv hk hc x w (f i) a b)

omit [BoundarylessManifold I M] in
theorem dRic_closed (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (x : M) (a u : TangentSpace I x) :
    dRic g x a u u = dRic g x u u a + dRic g x (J x u) (J x u) a := by
  obtain ⟨f,hf⟩ := exists_orthonormal_basis g x
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_add,dRic_complex hk hc f hf,dRic_complex hk hc f hf,
    dRic_complex hk hc f hf,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hk.square,dRm_neg₂]
  linarith only [dRm_bianchi g x a u (J x u) (f i) (J x (f i)),
    dRm_skew g x u (J x u) a (f i) (J x (f i))]

end AncientKRF.TwoPlanes
end
