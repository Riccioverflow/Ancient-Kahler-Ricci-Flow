import KRFRank.LocalBound

/-! # Local integral majorants and a finite cover -/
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


open MeasureTheory
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
    {F : ℝ → Z → ℝ}

def MajorizedAt (μ : Measure Z) (F : ℝ → Z → ℝ) (x : Z) : Prop :=
  ∃ (W : ℝ → Z → ℝ) (C : ℝ),
    (∀ ε, 0 < ε → Integrable (W ε) μ ∧ (∫ y, W ε y ∂μ) ≤ C ∧ ∀ y, 0 ≤ W ε y) ∧
    ∀ᶠ y in 𝓝 x, ∀ ε, 0 < ε → ε ≤ 1 → |F ε y| ≤ Real.sqrt ε * W ε y

theorem majorant_limit [CompactSpace Z]
    (hi : ∀ ε, 0 < ε → Integrable (F ε) μ)
    (hl : ∀ x, MajorizedAt μ F x) :
    Tendsto (fun ε => ∫ y, F ε y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  choose W C hW hL using hl
  let U := fun x => interior {y | ∀ ε, 0 < ε → ε ≤ 1 → |F ε y| ≤ Real.sqrt ε * W x ε y}
  have hc : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hL x)⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior) hc
  have ht : Tendsto (fun ε => Real.sqrt ε * ∑ x ∈ S, C x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).mul_const (∑ x ∈ S, C x)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε hε
  have h₁ : ∀ x ∈ S, Integrable (W x ε) μ := fun x _ => (hW x ε hε.1).1
  have h₂ := integrable_finsetSum S h₁
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (hi ε hε.1).norm (h₂.const_mul (Real.sqrt ε)) ?_).trans ?_)
  · intro y
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hS (mem_univ y))
    have hl' : ∀ t, 0 < t → t ≤ 1 → |F t y| ≤ Real.sqrt t * W x t y := interior_subset hy
    simp only [Real.norm_eq_abs]
    exact (hl' ε hε.1 hε.2.le).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun z => W z ε y) (fun z _ => (hW z ε hε.1).2.2 y) hx)
        (Real.sqrt_nonneg _))
  rw [integral_const_mul,integral_finsetSum S h₁]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => (hW x ε hε.1).2.1) (Real.sqrt_nonneg _)

end AncientKRF.Soliton.Newton
end
