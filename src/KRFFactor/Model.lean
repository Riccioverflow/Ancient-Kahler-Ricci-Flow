import KRFFactor.Inherit
import KRFFactor.Flat
import KRFCover.Descent
import DifferentialGeometry.Geometry.Metric.Pullback.Product

/-! # Replace the flat factor by the same complex Euclidean model at all times -/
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
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {a : ℝ → SmoothRiemannianMetric (𝓡 n) M}

variable {m : ℕ}
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}
variable {j : ℕ}
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z} {q : X}

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option backward.isDefEq.respectTransparency false

/-- The combined model is in the form required for descent from the cover. -/
theorem replace_flat
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (F.S.metric t).prod (G.S.metric t))
    (hflat : ComplexEuclidean G U q) :
    ∃ (k : ℕ) (_ : m = 2*k)
      (f : (M × CSpace k) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,CSpace k),𝓡 j⟯ Z),
      (∀ x v, mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x (Cover.modelRotation J k x v) =
        W (f x) (mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x v)) ∧
      ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) f =
        (F.S.metric t).prod (euclideanMetric (E := CSpace k)) := by
  obtain ⟨k,hd,φ,_,hφ,hg⟩ := hflat
  rw [finrank_euclideanSpace_fin] at hd
  let ι := (Diffeomorph.refl (𝓡 n) M ∞).prodCongrCross φ
  let I := (𝓡 n).prod 𝓘(ℝ,CSpace k)
  let R := (𝓡 n).prod (𝓡 m)
  refine ⟨k,hd,ι.trans e,?_,?_⟩
  · intro x v
    have hι (w : TangentSpace I x) : mfderiv I R ι x w =
        (w.1,mfderiv 𝓘(ℝ,CSpace k) (𝓡 m) φ x.2 w.2) := by
      unfold ι I R
      rw [Diffeomorph.coe_prodCongrCross]
      change mfderiv _ _ (Prod.map id φ) x w = _
      rw [mfderiv_prodMap mdifferentiableAt_id (φ.contMDiff.mdifferentiableAt (by simp)),
        mfderiv_id]
      rfl
    have hr : mfderiv I R ι x (Cover.modelRotation J k x v) =
        (J (ι x).1 (mfderiv I R ι x v).1,U (ι x).2 (mfderiv I R ι x v).2) := by
      rw [hι,hι]
      exact Prod.ext rfl (hφ x.2 v.2)
    change mfderiv I (𝓡 j) (e ∘ ι) x (Cover.modelRotation J k x v) =
      W (e (ι x)) (mfderiv I (𝓡 j) (e ∘ ι) x v)
    rw [mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp))
      (ι.contMDiff.mdifferentiableAt (by simp))]
    change mfderiv R (𝓡 j) e (ι x) (mfderiv I R ι x (Cover.modelRotation J k x v)) = _
    rw [hr]
    exact hj (ι x) (mfderiv I R ι x v)
  · intro t ht
    unfold ι
    rw [← pullbackMetricCross_trans,he t ht,pullbackMetricCross_prodCongrCross,
      pullbackMetricCross_refl,hg t ht]

end AncientKRF.Factor
end
