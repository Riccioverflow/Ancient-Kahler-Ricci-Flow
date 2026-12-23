import KRFRank.NewtonDerivative

/-! # Tracing the differentiated endomorphism against a vector -/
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

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}



def contraction (g : SmoothRiemannianMetric I₁ M) (A : EndF) (x : M) (u : V x) : ℝ :=
  LinearMap.trace ℝ (V x) (((homBundleCovariantDerivativeGen I₁ M E V E V
    (leviCivitaConnection g) (leviCivitaConnection g)) A x).flip u).toLinearMap

theorem contraction_eq (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : EndF) (u : V x) :
    contraction g A x u = ∑ i, g.inner x (Dg A x (e i) u) (e i) :=
  orth_trace he ((Dg A x).flip u)

theorem contraction_scalar (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (f : SF) (u : V x) :
    (∑ i, g.inner x (Dg (scalar f) x (e i) u) (e i)) = mvfderiv I₁ (f : M → ℝ) x u := by
  conv_rhs => rw [← orth_coordinates e he u]
  simp only [map_sum,map_smul,smul_eq_mul,cov_scalar,smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.symm,mul_comm]

theorem contraction_succ (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight g x (e i) (d i)) (k : ℕ) (u : V x) :
    contraction g (transform g (k+1)) x u =
      mvfderiv I₁ (normalizedTrace (compose (transform g k) (shift g)) k : M → ℝ) x u -
      contraction g (transform g k) x (shift g x u) -
      ∑ i, remove (coeff g x) (d i) k * g.inner x (Dg (shift g) x (e i) u) (e i) := by
  rw [contraction_eq he,contraction_eq he,← contraction_scalar he,transform]
  simp only [cov_sub,sub_apply,cov_compose,map_sub,map_add,add_apply,
    fun i => transform_dual (hd i),Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

end AncientKRF.Soliton.Newton
end
