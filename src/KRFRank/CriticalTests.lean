import KRFRank.MetricFrame

/-! # The terminal plane in a local trivialization -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

open EntropyRigidity

variable [NeZero (Module.finrank ℝ E)]
variable {A L : E →L[ℝ] E} {C : ℝ} {k : ℕ}

theorem Comparable.tests (h : Comparable g x A C) (hx : gradFun g f x = 0)
    (hf : NonpositiveFrame g f x k)
    (heq : ∀ w, A (L w) = stepLinear g f x (A w)) :
    ∃ U : Submodule ℝ E, Module.finrank ℝ U = k ∧ ∀ v ∈ U, Band.Tests L C v := by
  obtain ⟨W,hW,hw⟩ := hf.final_space
  let T : E ≃ₗ[ℝ] V x := LinearEquiv.ofBijective A.toLinearMap h.bijective
  refine ⟨W.map T.symm.toLinearMap,(T.symm.submoduleMap W).finrank_eq.symm.trans hW,?_⟩
  rintro v ⟨w,hw',rfl⟩ y
  obtain ⟨e,d,he,hd⟩ := eigenbasis g f x
  obtain ⟨i,hi,hi'⟩ := h.component he y
  let α := (g.inner x (e i)).toLinearMap.comp T.toLinearMap
  refine ⟨α,Real.exp (d i),(Real.exp_pos _).le,hi,hi',fun u => ?_,fun hμ => ?_⟩
  · change g.inner x (e i) (A (L u)) = Real.exp _ * g.inner x (e i) (A u)
    rw [heq]
    exact mode_eq hx (hd i) _
  change g.inner x (e i) (T (T.symm w)) = 0
  rw [T.apply_symm_apply]
  exact hw w hw' _ _ (hd i) (Real.one_lt_exp_iff.mp hμ)


end AncientKRF.Soliton.Hamiltonian
end
