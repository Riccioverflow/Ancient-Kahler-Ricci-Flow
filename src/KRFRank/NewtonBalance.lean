import KRFRank.NewtonMultiplier

/-! # A weighted divergence identity between consecutive orders -/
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


variable {P : ℝ → ℝ}

def term (g : SmoothRiemannianMetric I₁ M) (f : SF) (P : ℝ → ℝ) (k : ℕ) (x : M) : ℝ :=
  multiplier g f P k x * response g f k x

def testField (hP : ContDiff ℝ ∞ P)
    (hz : ∀ y, gradFun g f y = 0 → P =ᶠ[𝓝 (f y)] 0) (k : ℕ) : VF :=
  ⟨fun x => multiplier g f P k x • flux g f k x,
   (multiplier_smooth hP hz k).smul_section (flux g f k).contMDiff⟩

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem div_testField (hk : IsKahler g J) (hb : StrictBK g J)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hP : ContDiff ℝ ∞ P) (hz : ∀ y, gradFun g f y = 0 → P =ᶠ[𝓝 (f y)] 0)
    (k : ℕ) (x : M) :
    divergenceG g (testField hP hz k) x =
      term g f (deriv P) k x + 2*((k:ℝ)+1) * term g f P (k+1) x := by
  rw [← divergence_levi_eq]
  change divergence lc (multiplier g f P k • (fun y => flux g f k y)) x = _
  rw [divergence_smul _ inferInstance
    ((multiplier_smooth hP hz k).mdifferentiable (by simp) x)
    ((flux g f k).contMDiff.mdifferentiable (by simp) x),
    show divergence lc (fun y => flux g f k y) x = divergenceG g (flux g f k) x from
      divergence_levi_eq g (flux g f k) x,div_flux hk hb hc hs]
  by_cases h : gradFun g f x = 0
  · have hf (j : ℕ) : flux g f j x = 0 := by
      change transform g j x (gradFun g f x) = _
      rw [h,map_zero]
    have hp : P (f x) = 0 := (hz x h).eq_of_nhds
    simp [term,multiplier,hp,response,hf]
  have hg : gradSq g f x ≠ 0 := (g.pos x (gradFun g f x) h).ne'
  rw [multiplier_deriv hP k _ hg,flux_deriv,square_flux hs]
  unfold term multiplier
  have he : (gradSq g f x)⁻¹ ^ (k+2) * gradSq g f x = (gradSq g f x)⁻¹ ^ (k+1) := by
    rw [pow_succ,mul_assoc,inv_mul_cancel₀ hg,mul_one]
  linear_combination -2 * ((k:ℝ)+1) * coeff g x (k+1) * P (f x) * he

end AncientKRF.Soliton.Newton
end
