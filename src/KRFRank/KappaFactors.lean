import KRFRank.PastTransfer
import KRFFactor.Inherit

/-! # Noncollapsing on both positive-dimensional factors of a fixed ancient product -/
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

variable {l m : ℕ} {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
  {κ δ : ℝ}

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {a : ℝ}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

variable [SigmaCompactSpace N] [SigmaCompactSpace X] [SigmaCompactSpace M]
  [ConnectedSpace N] [ConnectedSpace X]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {A : TangentJ (𝓡 l) N} {B : TangentJ (𝓡 m) X}

variable [NeZero l] [NeZero m]
open Backward

theorem Factor.kappa_of_fixed_product [ConnectedSpace M] (h : F.KappaSolution J κ)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M) (hj : Preserves e J A B)
    {g' : ℝ → SmoothRiemannianMetric (𝓡 l) N}
    {k' : ℝ → SmoothRiemannianMetric (𝓡 m) X}
    (he : ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (g' t).prod (k' t)) :
    ∃ (L : AncientFlow (𝓡 l) N) (R : AncientFlow (𝓡 m) X) (c d : ℝ),
      L.KappaSolution A c ∧ R.KappaSolution B d ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (L.S.metric t).prod (R.S.metric t) := by
  obtain ⟨L,R,hL,hR,hl,bl,dl,hr,br,dr⟩ :=
    inherit_flows h e hj he (Classical.arbitrary N) (Classical.arbitrary X)
  rw [← hL,← hR] at he
  have nc := product_noncollapsed (F := L) (G := R) h.nc e he
  let : IsManifold (𝓡 l) 1 N := IsManifold.of_le (I := 𝓡 l) (n := ∞) (by decide)
  let : IsManifold (𝓡 m) 1 X := IsManifold.of_le (I := 𝓡 m) (n := ∞) (by decide)
  obtain ⟨c,d,hc,hd⟩ := kappa_of_product_nc hl bl dl hr br dr nc
  exact ⟨L,R,c,d,hc,hd,he⟩

omit [SigmaCompactSpace N] [SigmaCompactSpace X] [SigmaCompactSpace M] [NeZero l] [NeZero m] in
theorem Factor.positive_of_product
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M) (he : pullbackMetricCross G e = g.prod k)
    (hp : ∀ z v, v ≠ 0 → 0 < ricciTensor G z v v) :
    (∀ x v, v ≠ 0 → 0 < ricciTensor g x v v) ∧
    (∀ y w, w ≠ 0 → 0 < ricciTensor k y w w) := by
  have h (x : N) (y : X) (v : TangentSpace (𝓡 l) x) (w : TangentSpace (𝓡 m) y)
      (hv : (v,w) ≠ 0) : 0 < ricciTensor g x v v + ricciTensor k y w w := by
    have hr := ricciTensor_cross G e (x,y) (v,w) (v,w)
    rw [he,ricciTensor_productMetric] at hr
    let T := e.mfderivToContinuousLinearEquiv (by decide) (x,y)
    exact lt_of_lt_of_eq (hp _ _ ((map_ne_zero_iff T T.injective).mpr hv)) hr.symm
  constructor
  · intro x v hv
    have hh := h x (Classical.arbitrary X) v 0 (fun hh => hv (congrArg Prod.fst hh))
    rwa [map_zero,add_zero] at hh
  intro y w hw
  have hh := h (Classical.arbitrary N) y 0 w (fun hh => hw (congrArg Prod.snd hh))
  rwa [map_zero,zero_add] at hh

end AncientKRF
end
