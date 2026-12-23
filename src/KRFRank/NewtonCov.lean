import KRFRank.NewtonField

/-! # Covariant differentiation of the Newton recursion -/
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

namespace AncientKRF.Soliton.Newton
open TwoPlanes
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}


omit [CompleteSpace E] in
theorem cov_add (A B : EndF) (x : M) (v : V x) :
    Dg (A+B : EndF) x v = Dg A x v + Dg B x v := by
  have ha := (Dg).isCovariantDerivativeOnUniv.add
    (A.contMDiff.mdifferentiable (by simp) x) (B.contMDiff.mdifferentiable (by simp) x)
  exact congr($ha v)

omit [CompleteSpace E] in
theorem cov_sub (A B : EndF) (x : M) (v : V x) :
    Dg (A-B : EndF) x v = Dg A x v - Dg B x v := by
  rw [eq_sub_iff_add_eq,← cov_add,sub_add_cancel]

omit [CompleteSpace E] in
theorem cov_identity (x : M) (v : V x) : Dg identity x v = 0 := by
  have h := TensorNabla.homBundleCovariantDerivativeGen_id lc
  exact congr($h x v)

omit [CompleteSpace E] in
theorem cov_scalar (f : SF) (x : M) (v u : V x) :
    Dg (scalar f) x v u = mvfderiv I₁ (f : M → ℝ) x v • u := by
  have ha := (Dg).isCovariantDerivativeOnUniv.leibniz
    ((identity (E := E) (M := M)).contMDiff.mdifferentiable (by simp) x)
    (f.contMDiff.mdifferentiable (by simp) x)
  have he : Dg (scalar f) x v = f x • Dg identity x v +
      mvfderiv I₁ (f : M → ℝ) x v • identity x := congr($ha v)
  rw [he,cov_identity,smul_zero,zero_add]
  rfl

omit [CompleteSpace E] in
theorem cov_compose (A B : EndF) (x : M) (v u : V x) :
    Dg (compose A B) x v u = Dg A x v (B x u) + A x (Dg B x v u) := by
  have hh := homBundleCovariantDerivativeGen_comp lc lc lc
    (B.contMDiff.mdifferentiable (by simp) x) (A.contMDiff.mdifferentiable (by simp) x) v
  exact congr($hh u)

omit [CompleteSpace E] in
theorem cov_trace (A : EndF) (x : M) (v : V x) :
    mvfderiv I₁ (trace A : M → ℝ) x v =
      LinearMap.trace ℝ (V x) (Dg A x v).toLinearMap :=
  mvfderiv_trace_eq_trace_covariantDerivative lc (A.contMDiff.mdifferentiable (by simp) x) v

end AncientKRF.Soliton.Newton
end
