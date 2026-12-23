import KRFRank.ResiduePole
import KRFRank.SmoothRoot
import KRFRank.CriticalControl
import KRFRank.LevelPower

/-! # Local domination from the nullity bound and the smooth root -/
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

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

theorem critical_majorant (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1)
    (h : ∀ x (v : V x) (b : ℝ), v ≠ 0 → Weight g x v b → |b| < 1)
    (hx : gradFun g f x = 0)
    {k i m z : ℕ} (hm : Rk = 2*m) (hi : k+i = m) (hz : z < m)
    (hr : ∀ y ∈ criticalLevel g f (f x), Module.finrank ℝ (weightSpace g y 0) ≤ 2*z)
    (hP : SmoothRoot P (f x) (z+1)) :
    MajorizedAt (μg g) (residue g f (iteratedDeriv i P) k) x := by
  let D := min (m-z) (k+1)
  let l := z+1-i
  have he : k+1 = l+D := by unfold l D; omega
  have hD : 0 < D := by unfold D; omega
  let s : ℝ := (D:ℝ)-1/2
  have hs' : 0 ≤ s := by
    have hh : (1:ℝ) ≤ D := by exact_mod_cast hD
    unfold s; linarith
  have ht (y) (hy : y ∈ criticalLevel g f (f x)) :
      2*s+1/2 < (Rk : ℝ) - Module.finrank ℝ (weightSpace g y 0) := by
    have hh : 2*D + Module.finrank ℝ (weightSpace g y 0) ≤ Rk := by
      have hu := hr y hy
      unfold D
      omega
    have hh' : 2*(D:ℝ) + Module.finrank ℝ (weightSpace g y 0) ≤ Rk := by exact_mod_cast hh
    unfold s
    linarith
  obtain ⟨B,K,hB,hB',hK⟩ := level_power hk hb hs h hs' ht
  obtain ⟨A,hA,hA'⟩ := critical_control hk hs hx
  obtain ⟨R,hR,hR'⟩ := hP.iter i
  let C := |R (f x) * coeff g x k| + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : Continuous (fun y => |R (f y) * coeff g y k|) :=
    ((hR.continuous.comp f.contMDiff.continuous).mul (coeff_cont g k)).abs
  refine pole_majorant hD he (show 0 ≤ A^l * C by positivity) hB hK ?_
  filter_upwards [hB' x rfl,hA',hu.continuousAt.eventually
    (gt_mem_nhds (show |R (f x) * coeff g x k| < C from lt_add_of_pos_right _ one_pos))]
    with y hy hy' hd
  refine ⟨hy.le,?_⟩
  rw [hR',mul_assoc,abs_mul,abs_pow]
  have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy' l) hd.le
    (abs_nonneg _) (pow_nonneg (mul_nonneg hA.le (gradSq_nonneg g f y)) _)
  rw [mul_pow,mul_right_comm] at hh
  exact hh

end AncientKRF.Soliton.Newton
end
