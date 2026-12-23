import KRFRank.NewtonResponse
import KRFRank.CriticalValues
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # A nonnegative denominator vanishing on a single critical level -/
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

theorem separate_value {S : Set ℝ} (hs : S.Finite) (a : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 ≤ φ t) ∧ φ =ᶠ[𝓝 a] 0 ∧
      ∀ t ∈ S, φ t = 0 → t = a := by
  let T := S \ {a}
  have ha : a ∉ T := fun h => h.2 rfl
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((hs.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds ha)
  let ψ : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun t => 1 - ψ t,contDiff_const.sub ψ.contDiff,fun _ => sub_nonneg.mpr ψ.le_one,
    ?_,fun t ht hz => ?_⟩
  · filter_upwards [ψ.eventuallyEq_one] with t he
    exact sub_eq_zero.mpr he.symm
  by_contra h
  have hh : ψ t = 0 := ψ.zero_of_le_dist (le_of_not_gt fun hl =>
    hr' (Metric.mem_ball.mpr hl) ⟨ht,h⟩)
  change 1 - ψ t = 0 at hz
  rw [hh,sub_zero] at hz
  exact one_ne_zero hz

omit [CompleteSpace E] [T2Space M] in
theorem level_denominator (g : SmoothRiemannianMetric I₁ M) (f : SF)
    (hf : ((f : M → ℝ) '' {z | gradFun g f z = 0}).Finite) (a : ℝ) :
    ∃ B : SF, (∀ y : M, 0 ≤ B y) ∧
      (∀ y : M, B y = 0 → gradFun g f y = 0 ∧ f y = a) ∧
      ∀ y : M, f y = a → (B : M → ℝ) =ᶠ[𝓝 y] gradSq g f := by
  obtain ⟨φ,hφ,hφ',hl,he⟩ := separate_value hf a
  let B : SF := ⟨fun x => gradSq g f x + φ (f x),
    (gradSq_smooth g f).add (hφ.contMDiff.comp f.contMDiff)⟩
  refine ⟨B,fun y => add_nonneg (gradSq_nonneg g f y) (hφ' _),?_,?_⟩
  · intro y hy
    change gradSq g f y + φ (f y) = 0 at hy
    have hz : gradFun g f y = 0 := by
      by_contra hn
      exact (add_pos_of_pos_of_nonneg (show 0 < gradSq g f y from g.pos _ _ hn) (hφ' _)).ne' hy
    exact ⟨hz,he _ ⟨y,hz,rfl⟩ (by linarith only [hy,hφ' (f y),gradSq_nonneg g f y])⟩
  intro y hy
  rw [← hy] at hl
  filter_upwards [f.contMDiff.continuous.continuousAt.eventually hl] with z h
  change gradSq g f z + φ (f z) = _
  exact add_eq_left.mpr h

end AncientKRF.Soliton.Newton
end
