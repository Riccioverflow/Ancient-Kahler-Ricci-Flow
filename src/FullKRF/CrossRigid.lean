import KRFRank.LocalRigid

/-! # Uniqueness of germs into a second manifold by their first order data -/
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
  [T2Space M]


namespace Paper.Cross
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] {k : SmoothRiemannianMetric (𝓡 n) N}
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → N}



def IsoAt (g : SmoothRiemannianMetric (𝓡 n) M) (k : SmoothRiemannianMetric (𝓡 n) N) (x : M) (a : M → N) : Prop :=
  IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ a x ∧
    ∀ v w : TangentSpace (𝓡 n) x, g.inner x v w =
      k.inner (a x) (mfderiv (𝓡 n) (𝓡 n) a x v) (mfderiv (𝓡 n) (𝓡 n) a x w)

omit [T2Space M] [T2Space N] in
theorem restrict_deriv (O : Opens M) (ha : ∀ x ∈ (O : Set M), IsoAt g k x a) (x : O)
    (z : TangentSpace I x) :
    mfderiv I I (fun y : O => a (y : M)) x z = mfderiv I I a (x : M) z := by
  have hc := mfderiv_comp_apply x ((ha _ x.2).1.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val («I» := I) (U := O) (n := ∞)).mdifferentiable (by simp) x) z
  exact hc.trans (congrArg (mfderiv I I a (x : M)) (mfderiv_subtype_val_apply («I» := I) O x z))

theorem rigid_open (hU : IsOpen U) (hc : IsPreconnected U) (hp : p ∈ U)
    (ha : ∀ x ∈ U, IsoAt g k x a) (hb : ∀ x ∈ U, IsoAt g k x b)
    (he : a p = b p) (hd : mfderiv I I a p = mfderiv I I b p) :
    EqOn a b U := by
  let O : Opens M := ⟨U,hU⟩
  let : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hc
  have hl (f : M → N) (hf : ∀ x ∈ U, IsoAt g k x f) :
      IsLocalDiffeomorph I I ∞ (fun x : O => f (x : M)) :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open O (fun x => (hf x x.2).1)
  have hm (f : M → N) (hf : ∀ x ∈ U, IsoAt g k x f) (x : O) (v w : TangentSpace I x) :
      (g.restrictOpen O).inner x v w =
        k.inner (f x) (mfderiv I I (fun y : O => f (y : M)) x v)
          (mfderiv I I (fun y : O => f (y : M)) x w) := by
    rw [restrict_deriv O hf,restrict_deriv O hf]
    exact (hf x x.2).2 v w
  let z : O := ⟨p,hp⟩
  have e := localIso_rigid (g.restrictOpen O) k (hl a ha) (hl b hb) (hm a ha) (hm b hb)
    z he (by
      apply ContinuousLinearMap.ext
      intro v
      exact (restrict_deriv O ha z v).trans
        ((DFunLike.congr_fun hd v).trans (restrict_deriv O hb z v).symm))
  exact fun x hx => congrFun e (⟨x,hx⟩ : O)

end Paper.Cross
end AncientKRF
end
