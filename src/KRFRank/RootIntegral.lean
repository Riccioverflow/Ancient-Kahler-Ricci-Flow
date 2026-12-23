import KRFRank.RegularMajorant
import KRFRank.CriticalMajorant

/-! # Moment vanishing with the maximal nullity on each individual critical level -/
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

theorem root_integral (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1)
    (h : ∀ x (v : V x) (b : ℝ), v ≠ 0 → Weight g x v b → |b| < 1)
    {m : ℕ} (hd : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hz : ∀ x, gradFun g f x = 0 → ∃ z : ℕ, z < m ∧
      (∀ y ∈ criticalLevel g f (f x), Module.finrank ℝ (weightSpace g y 0) ≤ 2*z) ∧
      SmoothRoot P (f x) (z+1)) :
    (∫ x, iteratedDeriv m P (f x) ∂μg g) = 0 := by
  refine integral_vanishes hk hb hs hd hP ?_
  intro k i hi
  have h₁ (ε : ℝ) (hε : 0 < ε) :
      Integrable (residue g f (iteratedDeriv i P) k ε) (μg g) :=
    residue_integrable (smooth_deriv_iter hP i) hε k
  have h₂ (x : M) : MajorizedAt (μg g) (residue g f (iteratedDeriv i P) k) x := by
    by_cases hx : gradFun g f x = 0
    · obtain ⟨z,hz',hr,hp⟩ := hz x hx
      exact critical_majorant hk hb hs h hx hd hi hz' hr hp
    exact regular_majorant (smooth_deriv_iter hP i) hx k
  exact majorant_limit h₁ h₂

end AncientKRF.Soliton.Newton
end
