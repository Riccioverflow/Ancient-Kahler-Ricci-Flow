import KRFRank.Forward
import KRFSurface.Symmetry
import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity

/-! # Rigidity of the point reflections on a single time slice -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


namespace Symmetry
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}


structure Reflection (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (s : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M) :
    Prop where
  fixed : s p = p
  neg : ∀ v : TangentSpace (𝓡 n) p, mfderiv (𝓡 n) (𝓡 n) s p v = -v
  iso : pullbackMetricCross g s = g

omit [SigmaCompactSpace M] in
theorem rigid (hs : pullbackMetricCross g s = g) (hr : pullbackMetricCross g r = g)
    (hp : s p = r p)
    (hd : ∀ v : TangentSpace I p, mfderiv I I s p v = mfderiv I I r p v) :
    s = r := by
  have aux (f : M ≃ₘ⟮I,I⟯ M) (hf : pullbackMetricCross g f = g) (x : M)
      (v w : TangentSpace I x) :
      g.inner x v w = g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w) := by
    rw [← pullbackMetricCross_inner,hf]
  exact Diffeomorph.ext (congrFun (localIso_rigid g g s.isLocalDiffeomorph
    r.isLocalDiffeomorph (aux s hs) (aux r hr) p hp (ContinuousLinearMap.ext hd)))

omit [SigmaCompactSpace M] in
theorem Reflection.unique (hs : Reflection g p s) (hr : Reflection g p r) : s = r :=
  rigid hs.iso hr.iso (hs.fixed.trans hr.fixed.symm) fun v => (hs.neg v).trans (hr.neg v).symm

omit [SigmaCompactSpace M] in
theorem Reflection.involutive (hs : Reflection g p s) : Function.Involutive s := by
  have he : s.trans s = Diffeomorph.refl I M ∞ := by
    apply rigid (g := g) (p := p)
    · rw [← pullbackMetricCross_trans,hs.iso,hs.iso]
    · rw [pullbackMetricCross_refl]
    · change s (s p) = p
      rw [hs.fixed,hs.fixed]
    intro v
    change mfderiv I I ((s : M → M) ∘ s) p v = mfderiv I I (id : M → M) p v
    rw [mfderiv_comp_apply p (s.contMDiff.mdifferentiableAt (by decide))
      (s.contMDiff.mdifferentiableAt (by decide)),mfderiv_id,hs.neg]
    have hu (x : M) (w : EuclideanSpace ℝ (Fin n)) :
        (mfderiv I I s x (-w) : EuclideanSpace ℝ (Fin n)) = -mfderiv I I s x w :=
      map_neg _ w
    change (mfderiv I I s (s p) (-v) : EuclideanSpace ℝ (Fin n)) = v
    rw [hu,hs.fixed,hs.neg,neg_neg]
  intro x
  exact DFunLike.congr_fun he x

end Symmetry
end AncientKRF
end
