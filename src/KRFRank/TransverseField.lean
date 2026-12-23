import KRFRank.SquareHessian
import KRFRank.WeightCount

/-! # A smooth polynomial approximation to the inverse on nonzero weights -/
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

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open EntropyRigidity


def approxInverse (g : SmoothRiemannianMetric I₁ M) : ℕ → EndF
  | 0 => 0
  | k+1 => shift g + compose (identity - compose (shift g) (shift g)) (approxInverse g k)

omit [CompleteSpace E] in
theorem approx_action {a : ℝ} (hw : Weight g x v a) (k : ℕ) :
    approxInverse g k x (shift g x v) = (1 - (1-a^2)^k) • v := by
  induction k with
  | zero =>
    change (0 : V x) = _
    rw [pow_zero,sub_self,zero_smul]
  | succ k ih =>
    change shift g x (shift g x v) + (approxInverse g k x (shift g x v) -
      shift g x (shift g x (approxInverse g k x (shift g x v)))) = _
    rw [ih]
    simp only [shift_weight hw,map_smul,smul_smul,← sub_smul,← add_smul]
    congr 1
    ring

omit [CompleteSpace E] in
theorem approx_commute (g : SmoothRiemannianMetric I₁ M) (k : ℕ) (x : M) (v : V x) :
    shift g x (approxInverse g k x v) = approxInverse g k x (shift g x v) := by
  induction k with
  | zero => exact map_zero (shift g x)
  | succ k ih =>
    change shift g x (shift g x v + (approxInverse g k x v -
      shift g x (shift g x (approxInverse g k x v)))) =
      shift g x (shift g x v) + (approxInverse g k x (shift g x v) -
        shift g x (shift g x (approxInverse g k x (shift g x v))))
    rw [map_add,map_sub,ih]

def transverse (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) : VF :=
  fieldOnGrad g f (approxInverse g (2*k))

omit [CompleteSpace E] in
theorem div_transverse (hs : gradientRicciSoliton g f 1)
    (hz : gradFun g f x = 0) (hd : ∀ i, Weight g x (e i) (d i)) (k : ℕ) :
    divergenceG g (transverse g f k) x = ∑ i, (1 - (1-(d i)^2)^(2*k)) := by
  rw [← divergence_levi_eq,divergence_eq]
  change LinearMap.trace ℝ (V x) (lc (transverse g f k) x).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ e,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change e.repr (lc (fieldOnGrad g f (approxInverse g (2*k))) x (e i)) i = _
  rw [fieldOnGrad_critical hs hz,approx_action (hd i)]
  simp

end AncientKRF.Soliton.Newton
end
