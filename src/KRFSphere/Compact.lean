import KRFSphere.Exclusion
import DifferentialGeometry.Geometry.Operator.HessianExtrema

/-! # A compact pointed limit cannot map by a chart to a strict PSH target -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
namespace AncientKRF.Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {ρ : M → ℝ}

theorem StrictPSH.no_compact_open (hr : StrictPSH g J ρ)
    {U : Set M} (hu : U.Nonempty) (ho : IsOpen U) (hc : IsCompact U) : False := by
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hu hr.smooth.continuous.continuousOn
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  have h := hessFun_apply_self_nonpos_at_spatial_max g
    (hm.isLocalMax (ho.mem_nhds hx)) hr.smooth
  exact (hr.positive x v hv).not_ge (add_nonpos (h v) (h _))

theorem StrictPSH.noncompact_chart (hr : StrictPSH g J ρ)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [Nonempty N]
    (D : PartialDiffeomorph I I N M ∞) (hd : univ ⊆ D.source) :
    ¬CompactSpace N := by
  intro hc
  have he : D '' univ = D.target := by
    refine Subset.antisymm (image_subset_iff.mpr (fun x hx => D.map_source (hd hx))) ?_
    exact fun x hx => ⟨D.symm x,mem_univ _,D.right_inv hx⟩
  have ho : IsOpen (D '' univ) := he.symm ▸ D.open_target
  exact hr.no_compact_open (univ_nonempty.image D) ho
    (isCompact_univ.image_of_continuousOn (D.contMDiffOn.continuousOn.mono hd))

end AncientKRF.Sphere
end
