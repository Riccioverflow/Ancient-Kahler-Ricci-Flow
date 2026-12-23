import KRFRank.ResiduePole
import KRFRank.RegularLimit

/-! # Local domination away from the critical set -/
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


open MeasureTheory DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₁ M
variable {s ε a : ℝ} {B : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {P : ℝ → ℝ}

variable [CompactSpace M]

omit [CompleteSpace E] in
theorem regular_majorant (hP : ContDiff ℝ ∞ P) (hx : gradFun g f x ≠ 0) (k : ℕ) :
    MajorizedAt (μg g) (residue g f P k) x := by
  let b := gradSq g f x / 2
  have hq : 0 < gradSq g f x := g.pos _ _ hx
  have hb : 0 < b := half_pos hq
  let B : SF := ⟨fun _ => b,contMDiff_const⟩
  let s := ((k+1:ℕ):ℝ)-1/2
  have hs : 0 ≤ s := by unfold s; push_cast; linarith
  let C := |P (f x) * coeff g x k| + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hB : ∀ y : M, 0 ≤ B y := fun _ => hb.le
  refine pole_majorant (D := k+1) (l := 0) (Nat.succ_pos _) (zero_add _).symm hc hB
    (K := ∫ _y : M, b^(-s) ∂μg g) ?_ ?_
  · intro ε hε
    apply integral_mono (int_of_cont g (inversePower hB hε s).contMDiff.continuous)
      (int_of_cont g continuous_const)
    exact fun _ => Real.rpow_le_rpow_of_nonpos hb (le_add_of_nonneg_right hε.le)
      (neg_nonpos.mpr hs)
  have hu : Continuous (fun y => |P (f y) * coeff g y k|) :=
    ((hP.continuous.comp f.contMDiff.continuous).mul (coeff_cont g k)).abs
  filter_upwards [(gradSq_smooth g f).continuous.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hq)),hu.continuousAt.eventually
    (gt_mem_nhds (show |P (f x) * coeff g x k| < C from lt_add_of_pos_right _ one_pos))] with y hy hy'
  refine ⟨hy.le,?_⟩
  rw [pow_zero,mul_one]
  exact hy'.le

end AncientKRF.Soliton.Newton
end
