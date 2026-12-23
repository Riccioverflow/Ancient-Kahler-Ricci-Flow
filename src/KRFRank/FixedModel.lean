import KRFRank.InjectiveRadial

/-! # Restriction of a radial chart to the space of fixed vectors -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E



def fixedModel (A : M ≃ₘ⟮I₁,I₁⟯ M) (x : M) : Submodule ℝ E where
  carrier := {v | (mfderiv I₁ I₁ A x v : E) = (v : E)}
  zero_mem' := map_zero _
  add_mem' := by
    intro u v hu hv
    exact (map_add (mfderiv I₁ I₁ A x) u v).trans (congrArg₂ (fun b c : E => b+c) hu hv)
  smul_mem' := by
    intro c v hv
    exact (map_smul (mfderiv I₁ I₁ A x) c v).trans (congrArg (fun b : E => c • b) hv)

def Preserves (g : SmoothRiemannianMetric I₁ M) (A : M ≃ₘ⟮I₁,I₁⟯ M) : Prop :=
  ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w

variable {y : fixedComponent A p}

def RadialChart.liftFixed (he : RadialChart g y.val e) (ha : Preserves g A)
    (v : fixedModel A y.val) : fixedComponent A p :=
  ⟨e v,by
    have hf (s : ℝ) : A (e (s • (v:E))) = e (s • (v:E)) := by
      rw [he.equivariant A ha (fixed_apply y.property),map_smul]
      exact congrArg e (congrArg (fun w : E => s • w) v.property)
    simpa only [one_smul] using fixed_path y.property (he.geodesic v).1.continuous
      (by rw [zero_smul,he.center]) hf 1⟩

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [ConnectedSpace M] [NeZero Rk] in
theorem RadialChart.lift_center (he : RadialChart g y.val e) (ha : Preserves g A) :
    he.liftFixed ha 0 = y := Subtype.ext he.center

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [ConnectedSpace M] [NeZero Rk] in
theorem RadialChart.lift_cont (he : RadialChart g y.val e) (ha : Preserves g A) :
    ∀ᶠ u in 𝓝 0, ContinuousAt (he.liftFixed ha) u := by
  have ht : Tendsto (fun w : fixedModel A y.val => (w:E)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto
  filter_upwards [ht.eventually he.smooth] with u hu
  exact (hu.continuousAt.comp continuous_subtype_val.continuousAt).codRestrict (fun w => (he.liftFixed ha w).property)


end AncientKRF.Soliton
end
