import KRFRank.WeightTransfer

/-! # Separated compact subsets of critical points carrying Hessian eigenframes -/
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

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}



def NonpositiveFrame (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (d : ℕ) : Prop :=
  ∃ e : Fin d → V x, (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
    ∀ i, ∃ a, Eigen g f x (e i) a ∧ a ≤ 0

structure CriticalSubset (g : SmoothRiemannianMetric I₁ M) (f : SF)
    (S : Set M) (c : ℝ) (d : ℕ) : Prop where
  nonempty : S.Nonempty
  compact : IsCompact S
  stationary : ∀ x ∈ S, gradFun g f x = 0
  value : ∀ x ∈ S, f x = c
  isolated : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, gradFun g f y = 0 → y ∈ S
  frame : ∀ x ∈ S, NonpositiveFrame g f x d

theorem Eigen.signed_mul {a : ℝ} (he : Eigen g f x u a) (σ : ℝ) :
    Eigen g (signed σ f) x u (σ*a) := by
  unfold Eigen
  apply inner_ext_at g x
  intro v
  rw [inner_hess,signed_hess,← inner_hess,he,map_smul,map_smul,smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

omit [T2Space M] in
theorem signed_critical (g : SmoothRiemannianMetric I₁ M) (f : SF)
    {σ : ℝ} (hσ : σ ≠ 0) (x : M) :
    gradFun g (signed σ f) x = 0 ↔ gradFun g f x = 0 := by
  rw [signed_grad,smul_eq_zero,or_iff_right hσ]

end AncientKRF.Soliton.Hamiltonian
end
