import KRFFactor.AncientNormal
import KRFFactor.OrthogonalBlock
import KRFFactor.Flow

/-! # A fixed product at time zero has orthogonal blocks throughout the ancient flow -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
variable [I.Boundaryless] {f : M → ℝ}
open DifferentialGeometry.DifferentialForm (pullback exteriorDerivative_pullback pullback_apply)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [CompactSpace N]
  {a : SmoothRiemannianMetric 𝓘(ℝ,D) N} {A : TangentJ 𝓘(ℝ,D) N}
  {ι : N → M}
local notation "I₂" => 𝓘(ℝ,D)

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {X : Type*} [TopologicalSpace X] [ChartedSpace L X] [IsManifold 𝓘(ℝ,L) ∞ X] [T2Space X]
  {b : SmoothRiemannianMetric 𝓘(ℝ,L) X} {B : TangentJ 𝓘(ℝ,L) X}
  {pr : M → X}

local notation "I₃" => 𝓘(ℝ,L)
variable [CompleteSpace D] [CompleteSpace L] [SigmaCompactSpace X] [SigmaCompactSpace M]
    {U : TangentJ ((𝓘(ℝ,D)).prod (𝓘(ℝ,L))) (N × X)}
    {F : AncientFlow I M}


omit [CompleteSpace D] [CompleteSpace L] [SigmaCompactSpace N] [SigmaCompactSpace X]
  [CompactSpace N] [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ N] [T2Space N]
  [FiniteDimensional ℝ L] [IsManifold 𝓘(ℝ,L) ∞ X] [T2Space X] in
theorem product_fiber (hu : ∀ x v, U x v = (A x.1 v.1,B x.2 v.2)) (q : X) :
    FiberData U A B (fun y => (y,q)) Prod.snd := by
  refine ⟨contMDiff_id.prodMk contMDiff_const,contMDiff_snd,?_,?_,?_,?_⟩
  · intro y v
    rw [mfderiv_prod_left,hu]
    change (A y v,(0 : TangentSpace I₃ q)) = (A y v,B q 0)
    rw [map_zero]
  · intro p v
    rw [mfderiv_snd,hu]
    rfl
  · intro y w
    exact ⟨(0,w),by rw [mfderiv_snd]; rfl⟩
  · intro y v
    rw [mfderiv_snd,mfderiv_prod_left]
    change v.2 = 0 ↔ ∃ t : TangentSpace I₂ y, (t,(0 : TangentSpace I₃ q)) = v
    constructor
    · exact fun h => ⟨v.1,Prod.ext rfl h.symm⟩
    · rintro ⟨t,rfl⟩
      rfl

theorem product_orthogonal_past (e : (N × X) ≃ₘ⟮(𝓘(ℝ,D)).prod (𝓘(ℝ,L)),I⟯ M)
    (he : pullbackMetricCross (F.S.metric 0) e = a.prod b)
    (hj : Preserves e J A B)
    (hk : ∀ t ≤ 0, IsKahler (F.S.metric t) J)
    (hb : ∀ t ≤ 0, ∀ p, BKAt (F.S.metric t) J p)
    (t : ℝ) (ht : t ≤ 0) : OrthogonalBlocks (pullbackMetricCross (F.S.metric t) e) := by
  rintro ⟨y,q⟩ v w
  let R := changeModel F e
  have hu : ∀ p v, Descent.cross e J p v = (A p.1 v.1,B p.2 v.2) := by
    intro p v
    apply (e.mfderivToContinuousLinearEquiv (by simp) p).injective
    exact (Descent.cross_apply e J p v).trans (hj p v).symm
  obtain ⟨ha,hb',_⟩ := geometry_slices e hj he (hk 0 le_rfl) (hb 0 le_rfl) y q
  refine (product_fiber hu q).past (F := R) (fun r hr => Descent.kahler_cross e (hk r hr))
    (fun r hr p => Descent.bk_cross e (hk r hr) p (hb r hr _)) ha hb' y (0,w) ?_
    t ht (v,0) (by rw [mfderiv_snd]; rfl)
  intro u hm
  rw [mfderiv_snd] at hm
  change u.2 = 0 at hm
  change (pullbackMetricCross (F.S.metric 0) e).inner (y,q) u (0,w) = 0
  rw [he,SmoothRiemannianMetric.prod_inner]
  change a.inner y u.1 0 + b.inner q u.2 w = 0
  rw [hm,map_zero,map_zero,zero_apply,zero_add]

end AncientKRF.Factor
end
