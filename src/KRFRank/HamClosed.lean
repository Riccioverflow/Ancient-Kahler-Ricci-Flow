import KRFRank.HamHessian

/-! # The Kähler closure identity for the Hessian of a real holomorphy potential -/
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



variable (g f) in
theorem cov_inner (x : M) (v : V x)
    (Y Z : VF) (hy : lc Y x = 0) (hz : lc Z x = 0) :
    g.inner x (Dg (hess g f) x v (Y x)) (Z x) =
      mvfderiv I₁ (fun z => g.inner z (hess g f z (Y z)) (Z z)) x v := by
  let R := hess g f
  let Y' : VF := ⟨fun z => R z (Y z),R.contMDiff.clm_bundle_apply Y.contMDiff⟩
  have hd : Dg R x v (Y x) = lc Y' x v - R x (lc Y x v) :=
    homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc R Y x v
  have he := (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner v
    (Y'.contMDiff.mdifferentiable (by simp) x) (Z.contMDiff.mdifferentiable (by simp) x)
  change g.inner x (Dg R x v (Y x)) (Z x) =
    mvfderiv I₁ (fun z => g.inner z (Y' z) (Z z)) x v
  rw [he,hd,hy,hz]
  simp


theorem cov_hess_commute (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    (x : M) (u v : V x) : Dg (hess g f) x u (J x v) = J x (Dg (hess g f) x u v) := by
  obtain ⟨Y,rfl,hy⟩ := exists_section_with_value_and_covariantDerivative_zero lc x v
  let W : VF := ⟨fun y => hess g f y (Y y),(hess g f).contMDiff.clm_bundle_apply Y.contMDiff⟩
  have he : covApply lc (hk.rotate Y) (gradG g f) = fun y => J y (W y) :=
    funext fun y => hs y (Y y)
  have hr : lc (hk.rotate Y) x u = 0 := by
    refine (hk.parallel Y Y.contMDiff x u).trans ?_
    rw [hy]
    exact map_zero _
  change Dg (hess g f) x u (hk.rotate Y x) = _
  rw [cov_hess_apply,cov_hess_apply,he,hk.parallel W W.contMDiff x u,hr,hy]
  simp only [zero_apply,map_zero,sub_zero]
  rfl

theorem cov_move (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    (x : M) (u v w : V x) :
    g.inner x (Dg (hess g f) x u (J x v)) w =
      -g.inner x (Dg (hess g f) x u v) (J x w) := by
  rw [cov_hess_commute hk hs,Harnack.kahler_skew hk]

theorem cov_diag (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    (x : M) (u v : V x) : g.inner x (Dg (hess g f) x u (J x v)) v = 0 := by
  have hh := cov_move hk hs x u v v
  have he : g.inner x (Dg (hess g f) x u (J x v)) v =
      g.inner x (Dg (hess g f) x u v) (J x v) := by
    obtain ⟨Y,hY,hy⟩ := exists_section_with_value_and_covariantDerivative_zero lc x v
    obtain ⟨Z,hZ,hz⟩ := exists_section_with_value_and_covariantDerivative_zero lc x (J x v)
    rw [← hZ,← hY,cov_inner g f x u _ _ hz hy,cov_inner g f x u _ _ hy hz]
    exact congrArg (fun F : M → ℝ => mvfderiv I₁ F x u)
      (funext fun y => (symmetric g f y (Z y) (Y y)).trans (g.symm y _ _))
  linarith only [he,hh]

theorem closed (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    (x : M) (u v : V x) :
    g.inner x (Dg (hess g f) x u v) v =
      g.inner x (Dg (hess g f) x v u) v +
      g.inner x (Dg (hess g f) x (J x v) u) (J x v) := by
  have he (a b : V x) :
      g.inner x (Dg (hess g f) x a b) v - g.inner x (Dg (hess g f) x b a) v =
        -paperRm g x a b (gradG g f x) v := by
    rw [← sub_apply,← map_sub,hess_ricci_identity,g.symm]
    exact inner_operator g x a b (gradG g f x) v
  have hi := he (J x u) (J x v)
  rw [(hk.identities x).invariant,cov_diag hk hs,cov_move hk hs] at hi
  linarith only [hi,he u v]

end AncientKRF.Soliton.Hamiltonian
end
