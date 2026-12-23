import KRFRank.RigidMaps
import KRFRank.RectangleLaw

/-! # Isometries of four copies and the symmetry of the two outputs -/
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
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {p : M}
  {U : Set M} {a b : M → M}


variable {m : M → M → M} {F G : M × M → M × M}
local notation "I₂" => ModelWithCorners.prod I I
local notation "I₄" => ModelWithCorners.prod (ModelWithCorners.prod I I) (ModelWithCorners.prod I I)


omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem Rigid.transpose (g : SmoothRiemannianMetric I M) :
    Rigid ((g.prod g).prod (g.prod g)) Rectangles.transpose := by
  let a : (M × M) × (M × M) → M × M := Prod.map Prod.fst Prod.fst
  let b : (M × M) × (M × M) → M × M := Prod.map Prod.snd Prod.snd
  have ha : ContMDiff I₄ I₂ ∞ a := contMDiff_fst.prodMap contMDiff_fst
  have hb : ContMDiff I₄ I₂ ∞ b := contMDiff_snd.prodMap contMDiff_snd
  change Rigid _ (fun x => (a x,b x))
  refine .of_norm (ha.prodMk hb) ?_
  intro x v
  rw [mfderiv_prodMk (ha.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) _)]
  dsimp only [a,b]
  rw [mfderiv_prodMap mdifferentiableAt_fst mdifferentiableAt_fst,
    mfderiv_prodMap mdifferentiableAt_snd mdifferentiableAt_snd]
  simp only [mfderiv_fst,mfderiv_snd,SmoothRiemannianMetric.prod_inner]
  let e := fun x u => g.inner x u u
  exact add_add_add_comm (e x.1.1 v.1.1) (e x.2.1 v.2.1) (e x.1.2 v.1.2) (e x.2.2 v.2.2)

theorem Rigid.exchange_form [PreconnectedSpace M] (h : Rigid (g.prod g) F)
    (he : exchange m =ᶠ[𝓝 (p,p)] F) :
    F = exchange (fun x y => (F (x,y)).1) := by
  have he' : F ∘ Prod.swap = Prod.swap ∘ F := by
    apply (h.comp (.swap g)).eq ((Rigid.swap g).comp h) (p := (p,p))
    have ht : Tendsto Prod.swap (𝓝 (p,p)) (𝓝 (p,p)) := continuous_swap.tendsto _
    filter_upwards [he,he.comp_tendsto ht] with z hz hz'
    exact hz'.symm.trans (congrArg Prod.swap hz)
  funext z
  exact Prod.ext rfl (congrArg Prod.fst (congrFun he' z)).symm

end AncientKRF.Rectangles
end
