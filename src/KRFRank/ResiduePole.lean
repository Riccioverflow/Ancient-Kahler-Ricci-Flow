import KRFRank.LocalMajorant
import KRFRank.ResidueScalar
import KRFRank.RegularIntegral

/-! # From a local vanishing order to an integral majorant -/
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

variable [CompactSpace M] {k D l : ℕ} {C K : ℝ}

omit [CompleteSpace E] in
theorem pole_majorant (hD : 0 < D) (hk : k+1 = l+D)
    (hC : 0 ≤ C) (hB : ∀ y : M, 0 ≤ B y)
    (hm : ∀ ε : ℝ, 0 < ε → (∫ y, pole ((D:ℝ)-1/2) ε (B y) ∂μg g) ≤ K)
    (hn : ∀ᶠ y in 𝓝 x, B y ≤ gradSq g f y ∧
      |P (f y)*coeff g y k| ≤ C * (gradSq g f y)^l) :
    MajorizedAt (μg g) (residue g f P k) x := by
  let s := (D:ℝ)-1/2
  have hs : 0 ≤ s := by
    have hh : (1:ℝ) ≤ D := by exact_mod_cast hD
    unfold s; linarith
  let W := fun ε y => C * pole s ε (B y)
  refine ⟨W,C*K,fun ε hε => ?_,?_⟩
  · have hi : Integrable (fun y => pole s ε (B y)) (μg g) :=
      int_of_cont g (inversePower hB hε s).contMDiff.continuous
    refine ⟨hi.const_mul C,?_,fun y => mul_nonneg hC
      (Real.rpow_nonneg (add_nonneg (hB y) hε.le) _)⟩
    unfold W
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm ε hε) hC
  filter_upwards [hn] with y hy
  intro ε hε _
  exact (residue_scalar (gradSq_nonneg g f y) hε hC hk hy.2).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos (hB y) hε)
        (add_le_add_left hy.1 ε) (neg_nonpos.mpr hs)) hC) (Real.sqrt_nonneg _))

end AncientKRF.Soliton.Newton
end
