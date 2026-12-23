import KRFRank.SectionSpread
import DifferentialGeometry.Geometry.Boundary.SmoothAnnulus

/-! # Spatial propagation on a connected manifold -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t a c : ℝ}


theorem spread_spatial [ConnectedSpace M] (hk : F.Kahler J) (hd : Module.finrank ℝ E = 4)
    (hp : ∀ s < 0, ∀ z : M, ∀ y w, 0 ≤ difference (paperRm (F.S.metric s) z) (J z) y w)
    (ht : t < 0) (hx : SectionPositive (F.S.metric t) J x) :
    ∀ y : M, SectionPositive (F.S.metric t) J y := by
  let P := {y : M | SectionPositive (F.S.metric t) J y}
  have ho : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨δ,hδ,η,hη,_,V,hV,h⟩ := positive_cylinder hk ht (x := z) hz
    exact Filter.mem_of_superset hV fun y hy =>
      ⟨η,hη,h t ⟨sub_le_self _ hδ.le,le_rfl⟩ y hy⟩
  have hc : IsClosed P := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    by_cases hm : y ∈ P
    · exact hm
    obtain ⟨U,hU,hyU,_,_,h⟩ :=
      SmoothBumpFunction.exists_annulus_neighborhood (I := I) y (Omega := univ) Filter.univ_mem
    obtain ⟨z,hz,hz'⟩ := (mem_closure_iff.mp hy) U hU hyU
    have hne : z ≠ y := by rintro rfl; exact hm hz'
    obtain ⟨δ,hδ,η,hη,hη',V,hV,hl⟩ := positive_cylinder hk ht (x := z) hz'
    obtain ⟨ρ,r,R,hρ,_,_,hr,hK,_,hyr,hyR,hinner,hgrad⟩ :=
      h z hz y hyU hne V hV
    exact spread_annulus hk hd hp ht (sub_lt_self _ hδ) hη hη' hρ hr hK hgrad
      (fun s hs w hw => hl s hs w (hinner w hw)) hyr hyR
  have he : P = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨x,hx⟩
  intro y
  change y ∈ P
  rw [he]
  exact mem_univ _

end AncientKRF.TwoPlanes
end
