import KRFRank.NewtonCov

/-! # Covariant derivative of the raised Ricci endomorphism -/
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

open TensorNabla TensorNabla.Regularity
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates

def raised (g : SmoothRiemannianMetric I₁ M) : EndF :=
  ⟨ricciSharp g,ricciSharp_contMDiff g⟩

theorem dRic_normal (x : M) (v : V x)
    (Y Z : VF) (hy : lc Y x = 0) (hz : lc Z x = 0) :
    dRic g x v (Y x) (Z x) = mvfderiv I₁ (fun z => ricciTensor g z (Y z) (Z z)) x v := by
  let W : Fin 2 → VF := ![Y,Z]
  have hW (i : Fin 2) : lc (W i) x = 0 := by fin_cases i <;> [exact hy;exact hz]
  have he (y : M) : (fun i => W i y) = vec2 (I := I₁) (Y y) (Z y) := by
    funext i; fin_cases i <;> rfl
  have hh : vec3 (I := I₁) v (Y x) (Z x) = Fin.cons v (fun i => W i x) := by
    funext i; fin_cases i <;> rfl
  have ha := CovariantDerivative.multilinear_apply lc 2 (fun i y => W i y)
    (metricRicci g).mdifferentiableAt (fun i => (W i).mdifferentiableAt) v
  have hzero (i) : metricRicci g x
      (Function.update (fun j => W j x) i (lc (W i) x v)) = 0 :=
    (metricRicci g x).map_coord_zero i (by rw [Function.update_self,hW]; rfl)
  rw [dRic,hh,metricNabla0S_apply,totalNabla0SFun_apply_eq_multilinear]
  refine ha.trans ?_
  rw [Finset.sum_eq_zero (fun i _ => hzero i),sub_zero]
  have heq : (fun y => metricRicci g y (fun i => W i y)) =
      fun y => ricciTensor g y (Y y) (Z y) := by
    funext y
    rw [he,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor]
  rw [heq]

theorem cov_raised (x : M) (v u w : V x) :
    g.inner x (Dg (raised g) x v u) w = dRic g x v u w := by
  obtain ⟨Y,rfl,hy⟩ := exists_section_with_value_and_covariantDerivative_zero lc x u
  obtain ⟨Z,rfl,hz⟩ := exists_section_with_value_and_covariantDerivative_zero lc x w
  let R := raised g
  let Y' : VF := ⟨fun z => R z (Y z), R.contMDiff.clm_bundle_apply Y.contMDiff⟩
  have hd : Dg R x v (Y x) = lc Y' x v - R x (lc Y x v) :=
    homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc R Y x v
  have he := (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner v
    (Y'.contMDiff.mdifferentiable (by simp) x) (Z.contMDiff.mdifferentiable (by simp) x)
  have hR : (fun z => ricciTensor g z (Y z) (Z z)) = (fun z => g.inner z (Y' z) (Z z)) :=
    funext fun z => (inner_ricciSharp g z (Y z) (Z z)).symm
  rw [dRic_normal x v Y Z hy hz,hR,he,hd,hy,hz]
  simp

end AncientKRF.Soliton.Newton
end
