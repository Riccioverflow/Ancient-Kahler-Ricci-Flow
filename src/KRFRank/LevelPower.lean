import KRFRank.LevelDenominator
import KRFRank.TransverseUniform
import KRFRank.PowerBound

/-! # Inverse moment bound near a critical level with prescribed maximal nullity -/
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

theorem level_power (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1)
    (h : ∀ x (v : V x) (b : ℝ), v ≠ 0 → Weight g x v b → |b| < 1)
    (hs' : 0 ≤ s) (hr : ∀ x ∈ criticalLevel g f a,
      2*s+1/2 < (Rk : ℝ) - Module.finrank ℝ (weightSpace g x 0)) :
    ∃ (B : SF) (C : ℝ), (∀ y : M, 0 ≤ B y) ∧
      (∀ y, f y = a → (B : M → ℝ) =ᶠ[𝓝 y] gradSq g f) ∧
      ∀ ε : ℝ, 0 < ε → (∫ x, pole s ε (B x) ∂μg g) ≤ C := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨B,hB,hz,he⟩ := level_denominator g f (critical_values_finite hc hk hs) a
  obtain ⟨k,hk'⟩ := transverse_uniform hk hb hs h hr
  let X := transverse g f k
  have hd := (Local.divergence_g_contMDiff g X).continuous
  have h₀ (x) (hx : B x = 0) : ∀ᶠ y in 𝓝 x, 2*s+1/2 ≤ divergenceG g X y ∧
      mvfderiv I₁ (B : M → ℝ) y (X y) ≤ 2*B y := by
    have hu : 2*s+1/2 < divergenceG g X x := hk' x (hz x hx)
    have he' : ∀ᶠ y in 𝓝 x, (B : M → ℝ) =ᶠ[𝓝 y] gradSq g f :=
      (he x (hz x hx).2).eventuallyEq_nhds
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hu),he'] with y hy hq
    refine ⟨hy.le,?_⟩
    have hd' : mvfderiv I₁ (B : M → ℝ) y = mvfderiv I₁ (gradSq g f) y :=
      hq.mfderiv_eq (I := I₁) (I' := 𝓘(ℝ,ℝ))
    rw [hd',hq.eq_of_nhds]
    exact transverse_estimate hk hb hs y k
  obtain ⟨C,hC⟩ := power_bound g hB X hs' h₀
  exact ⟨B,C,hB,he,hC⟩

end AncientKRF.Soliton.Newton
end
