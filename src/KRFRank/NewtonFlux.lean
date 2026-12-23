import KRFRank.NewtonZero

/-! # Divergence of the Newton transforms applied to the soliton gradient -/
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


def flux (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) : VF :=
  ⟨fun x => transform g k x (gradG g f x),
    (transform g k).contMDiff.clm_bundle_apply (gradG g f).contMDiff⟩

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem div_flux (hk : IsKahler g J) (hb : StrictBK g J)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (k : ℕ) (x : M) :
    divergenceG g (flux g f k) x = 2*((k:ℝ)+1) * coeff g x (k+1) := by
  let A := transform g k
  let B := compose A (shift g)
  have hh : lc (flux g f k) x = (Dg A x).flip (gradG g f x) + B x := by
    apply ContinuousLinearMap.ext
    intro v
    have hi : Dg A x v (gradG g f x) =
        lc (flux g f k) x v - A x (lc (gradG g f) x v) :=
      homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc A (gradG g f) x v
    rw [shift_gradient hs] at hi
    exact (eq_sub_iff_add_eq.mp hi).symm
  rw [← divergence_levi_eq,divergence_eq]
  change LinearMap.trace ℝ (V x) (lc (flux g f k) x).toLinearMap = _
  rw [hh]
  change LinearMap.trace ℝ (V x)
    (((Dg A x).flip (gradG g f x)).toLinearMap + (B x).toLinearMap) = _
  rw [map_add]
  change contraction g (transform g k) x (gradG g f x) + trace B x = _
  rw [contraction_zero hk hb hc,zero_add]
  change trace B x = 2*((k:ℝ)+1)*(trace B x/(2*((k:ℝ)+1)))
  rw [mul_div_cancel₀ _ (by positivity : 2*((k:ℝ)+1) ≠ 0)]

end AncientKRF.Soliton.Newton
end
