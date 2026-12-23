import KRFRank.HamRestriction
import KRFRank.HamCount

/-! # Every nonconstant compact strict shrinker forces an overlap of the indices on a fixed component -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {L : List ℝ} {h : StrictShrinker G J f}

open Finset
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "Rk" => Module.finrank ℝ Eu
local notation "Tw" => TangentSpace I₁
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace



omit [SigmaCompactSpace M] in
theorem FastSlice.no_deficit (H : FastSlice h p q r) : ¬ FixedDeficit h := by
  classical
  rintro ⟨t,x,l,T,hx,hd,_,_,_,hc,hlt⟩
  let C := fixedComponent (action h.kahler f t) x
  obtain ⟨h₀,h₁,c,u,b,K,F,D⟩ := h.fixed_hamiltonian hx hd
  let : CompactSpace C := h₀
  let : ConnectedSpace C := h₁
  have he : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2*l))) = 2*l :=
    finrank_euclideanSpace_fin
  apply hlt.not_gt
  apply Hamiltonian.count D.kahler D.hol (D.controlled H) he T f (complexNullity G)
  intro z hz
  let S := T.filter (fun j => f j = F z)
  have hu (y : C) (hy : y ∈ criticalLevel b F (F z)) :
      ∃ j ∈ S, complexNullity G y.val ≤ complexNullity G j := by
    obtain ⟨j,hj,he',hs⟩ := hc y.val y.property ((D.critical y).mp hy.1)
    exact ⟨j,mem_filter.mpr ⟨hj,he'.trans ((D.potential y).symm.trans hy.2)⟩,hs⟩
  obtain ⟨j,hj,_⟩ := hu z ⟨hz,rfl⟩
  obtain ⟨a,ha,hm⟩ := S.exists_max_image (complexNullity G) ⟨j,hj⟩
  obtain ⟨hat,hav⟩ := mem_filter.mp ha
  refine ⟨a,hat,hav,fun y hy => ?_⟩
  obtain ⟨k,hk,hle⟩ := hu y hy
  refine (D.nullity_le y).trans ?_
  rw [nullity_double h.kahler]
  exact Nat.mul_le_mul_left _ (hle.trans (hm k hk))

theorem StrictShrinker.must_overlap (h : StrictShrinker G J f) (hf : ∃ x y, f x ≠ f y)
    {a : M → Fin Rk → ℝ} (ha : WeightEnumeration G a) : IndexOverlap h a := by
  obtain ⟨p,q,r,H⟩ := h.fast_slice hf
  exact (h.index_obstruction hf ha).resolve_right H.no_deficit

end Soliton

end AncientKRF
end
