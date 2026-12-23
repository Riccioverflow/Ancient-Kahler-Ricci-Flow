import KRFRank.RectangleRigid
import DifferentialGeometry.Geometry.Metric.Product

/-! # Composition, products and equality of local isometries on a whole manifold -/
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


def Rigid (g : SmoothRiemannianMetric I M) (a : M → M) : Prop :=
  ∀ x, IsoAt g x a

theorem Rigid.eq [PreconnectedSpace M] (ha : Rigid g a) (hb : Rigid g b)
    (he : a =ᶠ[𝓝 p] b) : a = b :=
  funext fun x => rigid_open isOpen_univ isPreconnected_univ (mem_univ p)
    (fun y _ => ha y) (fun y _ => hb y) he.eq_of_nhds he.mfderiv_eq (mem_univ x)

section
omit [T2Space M] [CompleteSpace E] [BoundarylessManifold I M]

theorem Rigid.of_norm (hs : ContMDiff I I ∞ a)
    (hn : ∀ x, ∀ v : TangentSpace I x,
      g.inner (a x) (mfderiv I I a x v) (mfderiv I I a x v) = g.inner x v v) : Rigid g a :=
  fun x => iso_of_norm isOpen_univ (fun y _ => hs y) (fun y _ => hn y) (mem_univ x)

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem Rigid.smooth (ha : Rigid g a) : ContMDiff I I ∞ a :=
  fun x => (ha x).1.contMDiffAt

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem Rigid.refl (g : SmoothRiemannianMetric I M) : Rigid g id := by
  intro x
  refine ⟨(Diffeomorph.refl I M ∞).isLocalDiffeomorph x,?_⟩
  intro v w
  rw [mfderiv_id]
  rfl

theorem Rigid.comp (ha : Rigid g a) (hb : Rigid g b) : Rigid g (a ∘ b) := by
  refine .of_norm (ha.smooth.comp hb.smooth) ?_
  intro x v
  rw [mfderiv_comp_apply x (ha.smooth.mdifferentiable (by simp) _)
    (hb.smooth.mdifferentiable (by simp) _),Function.comp_apply,
    ← (ha (b x)).2,← (hb x).2]

end

omit [CompleteSpace E] [BoundarylessManifold I M]

theorem Rigid.prod (ha : Rigid g a) (hb : Rigid g b) :
    Rigid (g.prod g) (Prod.map a b) := by
  refine .of_norm (ha.smooth.prodMap hb.smooth) ?_
  intro x v
  rw [SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner,
    mfderiv_prodMap (ha.smooth.mdifferentiable (by simp) _) (hb.smooth.mdifferentiable (by simp) _)]
  exact congrArg₂ (· + ·) ((ha _).2 v.1 v.1).symm ((hb _).2 v.2 v.2).symm

theorem Rigid.swap (g : SmoothRiemannianMetric I M) :
    Rigid (g.prod g) Prod.swap := by
  change Rigid (g.prod g) (fun z => (z.2,z.1))
  refine .of_norm (contMDiff_snd.prodMk contMDiff_fst) ?_
  intro x v
  rw [SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner,
    mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst,mfderiv_fst,mfderiv_snd]
  exact add_comm (g.inner x.2 v.2 v.2) (g.inner x.1 v.1 v.1)

end AncientKRF.Rectangles
end
