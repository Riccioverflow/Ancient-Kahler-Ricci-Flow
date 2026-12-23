import KRFRank.Transpose

/-! # Global rectangular identities from rigidity on the square and fourth power -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open Filter TopologicalSpace
open scoped Topology

namespace AncientKRF.Rectangles
open Geodesic.Naturality.LocalIsometry
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]  [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {p : M}
  {U : Set M} {a b : M → M}


variable {m : M → M → M} {F G : M × M → M × M}
local notation "I₂" => ModelWithCorners.prod I I
local notation "I₄" => ModelWithCorners.prod (ModelWithCorners.prod I I) (ModelWithCorners.prod I I)


theorem Rigid.rectangle [PreconnectedSpace M] {r : ℝ} {n : M → M → M}
    (h : Rigid (g.prod g) (exchange n)) (hl : LocalProduct r m)
    (he : exchange m =ᶠ[𝓝 (p,p)] exchange n) : RectangleLaw n := by
  obtain ⟨hi,hp⟩ := hl.permute he
  have hi' := (h.comp h).eq (.refl _) hi
  have hs := Rigid.transpose g
  have hb : Rigid ((g.prod g).prod (g.prod g)) (rows n) := h.prod h
  have hd : Rigid ((g.prod g).prod (g.prod g)) reverseLast :=
    (Rigid.refl (g.prod g)).prod (.swap g)
  have hp' := (hs.comp (hb.comp (hs.comp hb))).eq
    (hd.comp (hs.comp (hb.comp (hs.comp hd)))) hp
  have hr (x y z w) : n (n x y) (n z w) = n x w :=
    congrArg (fun q => q.1.1) (congrFun hp' ((x,y),(z,w)))
  refine ⟨fun x => ?_,hr⟩
  have hh : n (n x x) (n x x) = x := congrArg Prod.fst (congrFun hi' (x,x))
  exact (hr x x x x).symm.trans hh

end AncientKRF.Rectangles
end
