import KRFRank.ReturnFrame

/-! # An intrinsic pair of separated critical sets with overlapping nonpositive indices -/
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



structure Overlap (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M) (f : SF) : Prop where
  kahler : IsKahler g J
  positive : StrictBK g J
  hol : HolField g J (gradG g f)
  controlled : Controlled g f
  pair : ∃ (S T : Set M) (c d : ℝ) (k l : ℕ),
    CriticalSubset g (signed 1 f) S c k ∧ CriticalSubset g (signed (-1) f) T d l ∧
    Disjoint S T ∧ c+d ≤ 0 ∧ Rk ≤ k+l

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem dim_nonempty [ConnectedSpace M] {S T : Set M}
    (hs : S.Nonempty) (ht : T.Nonempty) (hd : Disjoint S T) :
    0 < Module.finrank ℝ E := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  by_contra! hn
  have he : Subsingleton E := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  have ho : IsOpen ({u} : Set M) := by
    have heq : ({u} : Set M) = (chartAt E u).source := by
      apply Set.Subset.antisymm
      · exact Set.singleton_subset_iff.mpr (mem_chart_source E u)
      intro y hy
      exact (chartAt E u).injOn hy (mem_chart_source E u) (Subsingleton.elim _ _)
    rw [heq]
    exact (chartAt E u).open_source
  have ha : IsClopen ({u} : Set M) := ⟨isClosed_singleton,ho⟩
  have hx : v ∈ ({u} : Set M) := by rw [ha.eq_univ (Set.singleton_nonempty u)]; trivial
  exact Set.disjoint_left.mp hd hu ((Set.mem_singleton_iff.mp hx) ▸ hv)

theorem Overlap.pos [ConnectedSpace M] (h : Overlap g J f) : 0 < Rk := by
  obtain ⟨S,T,c,d,k,l,hs,ht,hd,_⟩ := h.pair
  exact dim_nonempty (E := E) hs.nonempty ht.nonempty hd

end AncientKRF.Soliton.Hamiltonian
end
