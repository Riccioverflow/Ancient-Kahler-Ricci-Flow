import KRFRank.PlaneJacobi

/-! # Covariant derivatives in the two parallel distributions -/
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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


open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation

variable {A : Fin 4 → ∀ t, TangentSpace I (γ t)} {e : Fin 4 → TangentSpace I x}


namespace PlaneOrder
variable (D : PlaneOrder g J) {c : ℝ}

theorem pure_derivative (h : ProductSlice g J) (hγ : ContMDiff Iᵣ I ∞ γ)
    {Y : ∀ t, TangentSpace I (γ t)}
    (hd : DifferentiableAt ℝ (chartRepAt (I := I) γ Y 0) 0)
    (hp : ∀ t, D.reflect (γ t) (Y t) = c • Y t) :
    D.reflect (γ 0) (covDerivAlong (I := I) g γ Y 0) =
      c • covDerivAlong (I := I) g γ Y 0 := by
  obtain ⟨f,hf,h₁⟩ := D.frame (γ 0)
  obtain ⟨A,h₀,hA,ha⟩ := h.transport_frame hγ zero_lt_one hf
  have hs : D.form (γ 0) (A 0 0) (A 0 0) = 1 := by
    have hz : A 0 0 = f 0 := congrFun h₀ 0
    rw [hz,h₁,hf.toAdapted.contrast_first]
  have hD := D.transport_sign h hγ hA ha hs
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  apply (ha 0 ht).toAdapted.inner_ext h.dim
  intro i
  rw [D.reflect_frame (ha 0 ht) (hD 0 ht),map_smul,smul_eq_mul]
  have hh := Jacobi.parInner_deriv (n := ∞) (by simp) g γ (A i) Y 0
    (hγ 0) (hA i 0 ht).1 hd (hA i 0 ht).2
  have he (t) (hy : t ∈ Icc (0:ℝ) 1) :
      signPlane i * g.inner (γ t) (A i t) (Y t) = c * g.inner (γ t) (A i t) (Y t) := by
    have hh' := D.reflect_frame (ha _ hy) (hD _ hy) i (Y t)
    rw [hp,map_smul,smul_eq_mul] at hh'
    exact hh'.symm
  have hun := uniqueDiffOn_Icc zero_lt_one 0 ht
  exact (((hh.const_mul (signPlane i)).hasDerivWithinAt.congr
    (fun z hz => (he z hz).symm) (he 0 ht).symm).derivWithin hun).symm.trans
    ((hh.const_mul c).hasDerivWithinAt.derivWithin hun)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem orthogonal (hd : Module.finrank ℝ E = 4) {d : ℝ} (hc : c*d = -1)
    (hu : D.reflect x u = c • u) (hv : D.reflect x v = d • v) :
    g.inner x u v = 0 := by
  have he := D.isometry hd x u v
  rw [hu,hv] at he
  simp only [map_smul,smul_apply,smul_eq_mul] at he
  have hm := congrArg (fun z => z * g.inner x u v) hc
  linarith only [hm,he]

end PlaneOrder
end AncientKRF.TwoPlanes
end
