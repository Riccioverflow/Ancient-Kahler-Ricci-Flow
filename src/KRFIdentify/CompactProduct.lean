import KRFIdentify.ProductRank
import KRFRank.CompactDirection

/-! # Full rank on the product of two compact sources -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u v w
namespace AncientKRF.Factor
set_option maxHeartbeats 3000000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [CompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ}
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}
variable {j : ℕ}
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  [SimplyConnectedSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z} {q : X}

open Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {a : SmoothRiemannianMetric (𝓡 n) M}
    {b : SmoothRiemannianMetric (𝓡 m) X}


open Backward

open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open Product
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar



variable {d k : ℕ} {c : ℝ} {C : RicciFactor.{w} d c}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [CompactSpace Y] [Nonempty Y]

theorem compact_of_product_slice (hm : Product.Models C k P W)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (F.S.metric t).prod (G.S.metric t))
    (hk : F.Kahler J) (hb : F.HasBK J) (hd : n + Module.finrank ℝ E = d)
    {t : ℝ} (ht : t ≤ 0) {f : Y → X} (hf : ContMDiff 𝓘(ℝ,E) (𝓡 m) ∞ f)
    (hp : ∀ x, ∀ v : TangentSpace 𝓘(ℝ,E) x, v ≠ 0 →
      0 < ricciTensor (G.S.metric t) (f x)
        (mfderiv 𝓘(ℝ,E) (𝓡 m) f x v) (mfderiv 𝓘(ℝ,E) (𝓡 m) f x v)) :
    CompactSpace C.N := by
  let : SimplyConnectedSpace M := simply_left e
  let S := (𝓡 n).prod 𝓘(ℝ,E)
  let R := (𝓡 n).prod (𝓡 m)
  have hu : ContMDiff S R ∞ (Prod.map (id : M → M) f) := contMDiff_id.prodMap hf
  refine hm.compact_of_full (by rw [Module.finrank_prod,finrank_euclideanSpace_fin,hd])
    ht (e.contMDiff.comp hu) ?_
  rintro ⟨y,x⟩ ⟨v,w⟩ hn
  let L := mfderiv 𝓘(ℝ,E) (𝓡 m) f x
  have heq : mfderiv S R (Prod.map (id : M → M) f) (y,x) (v,w) = (v,L w) := by
    unfold S R
    rw [mfderiv_prodMap mdifferentiableAt_id (hf.mdifferentiableAt (by simp)),mfderiv_id]
    rfl
  rw [mfderiv_comp_apply _ (e.contMDiff.mdifferentiableAt (by decide))
    (hu.mdifferentiableAt (by decide)),heq,Function.comp_apply,
    ← ricciTensor_cross,he t ht,ricciTensor_productMetric]
  change 0 < ricciTensor (F.S.metric t) y v v + ricciTensor (G.S.metric t) (f x) (L w) (L w)
  have hl := AncientFlow.positive_of_compact_simply_connected hk hb t ht y
  by_cases hv : v = 0
  · have hw : w ≠ 0 := fun hw => hn (Prod.ext hv hw)
    rw [hv,map_zero,zero_add]
    exact hp x w hw
  by_cases hw : w = 0
  · rw [hw,map_zero,map_zero,add_zero]
    exact hl _ hv
  exact add_pos (hl _ hv) (hp _ _ hw)

end AncientKRF.Factor
end
