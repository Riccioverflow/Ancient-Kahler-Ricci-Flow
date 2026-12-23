import KRFRank.NewtonIntegral

/-! # Passing from local bounds to a common bound with a small positive parameter -/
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


theorem compact_local_upper {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → ℝ → ℝ}
    (hl : ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ ε, 0 < ε → F y ε ≤ C) :
    ∃ C > (0:ℝ), ∀ y ε, 0 < ε → F y ε ≤ C := by
  let U := fun C => interior {y : X | ∀ ε, 0 < ε → F y ε ≤ C}
  have hc : (univ : Set X) ⊆ ⋃ C : ℝ, U C := by
    intro x _
    obtain ⟨C,hC⟩ := hl x
    exact mem_iUnion.mpr ⟨C,mem_interior_iff_mem_nhds.mpr hC⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior) hc
  obtain ⟨K,hK⟩ := S.finite_toSet.bddAbove
  refine ⟨max 1 K,lt_max_of_lt_left one_pos,fun y ε hε => ?_⟩
  obtain ⟨C,hC,hy⟩ := mem_iUnion₂.mp (hS (mem_univ y))
  have h : ∀ t, 0 < t → F y t ≤ C := interior_subset hy
  exact (h ε hε).trans ((hK hC).trans (le_max_right _ _))

theorem compact_local_small {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → ℝ → ℝ}
    (hl : ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ ε, 0 < ε → ε ≤ 1 → F y ε ≤ C) :
    ∃ C > (0:ℝ), ∀ y ε, 0 < ε → ε ≤ 1 → F y ε ≤ C := by
  obtain ⟨C,hC,h⟩ := compact_local_upper (F := fun y ε => F y (min ε 1)) (by
    intro x
    obtain ⟨D,hD⟩ := hl x
    exact ⟨D,hD.mono fun _ h' ε hε => h' _ (lt_min hε one_pos) (min_le_right _ _)⟩)
  exact ⟨C,hC,fun y ε hε hε' => by simpa only [min_eq_left hε'] using h y ε hε⟩

end AncientKRF.Soliton.Newton
end
