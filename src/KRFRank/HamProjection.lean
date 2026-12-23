import KRFRank.HamSquared

/-! # Positive transverse Hessian and the squared distance to a projection -/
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



theorem kernel_projection (hp : gradFun g f x = 0) :
    ∃ P : E →L[ℝ] E, (∀ u, P (P u) = P u) ∧ (∀ u, hess g f x (P u) = 0) ∧
      ∀ v : E, P v = 0 → v ≠ 0 → 0 < hessFun g (Newton.gradNormSq g f) x v v := by
  let W := LinearMap.ker (hess g f x).toLinearMap
  obtain ⟨P,hP⟩ := exists_projector g W
  let L : E →ₗ[ℝ] E := P
  refine ⟨L.toContinuousLinearMap,fun u => ?_,fun u => (hP u).1,fun v hv hv' => ?_⟩
  · change P (P u) = P u
    by_contra he
    have ha := g.pos x _ (sub_ne_zero.mpr he)
    rw [map_sub (g.inner x),sub_apply,(hP (P u)).2 _ (W.sub_mem (hP _).1 (hP _).1),sub_self] at ha
    exact lt_irrefl _ ha
  rw [ham_square_hess hp]
  refine mul_pos two_pos (g.pos _ _ ?_)
  intro h
  have hh := (hP v).2 v h
  change P v = 0 at hv
  rw [hv,map_zero,zero_apply] at hh
  exact (g.pos x v hv').ne hh

theorem transverse_distance {P : E →L[ℝ] E} (hid : ∀ u, P (P u) = P u)
    {F : E → ℝ} (hd : ContDiffAt ℝ 2 F (0:E))
    (hc : ∀ᶠ u in 𝓝 (0:E), F (P u) = F 0 ∧ fderiv ℝ F (P u) = 0)
    (hp : ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv F 0 v) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝 (0:E), a * dist u (P u)^2 ≤ F u - F 0 := by
  let H := fun u : E => ‖u - P u‖^2
  have hH : ContDiff ℝ 2 H := (contDiff_id.sub P.contDiff).norm_sq ℝ
  have hz (u : E) : H (P u) = 0 := by simp [H,hid]
  have he (u : E) : fderiv ℝ H (P u) = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards with z
    rw [hz]
    exact sq_nonneg _
  obtain ⟨a,ha,hu⟩ := minimum_comparison hd hH.contDiffAt hid
    (hc.mono fun u h => ⟨h.1,h.2,by simp [H,hid],he u⟩) hp
  refine ⟨a,ha,?_⟩
  simpa only [H,map_zero,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),dist_eq_norm] using hu


end AncientKRF.Soliton.Hamiltonian
end
