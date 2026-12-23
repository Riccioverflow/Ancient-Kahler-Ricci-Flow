import FullKRF.ChartSheet
import FullKRF.SmoothArc

/-! # Moving full leaves inside an open preconnected region of a comparison chart -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.Topology
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε a R S : ℝ} {m : ℕ} {A B : LeafProduct H}


variable {K : TangentJ (𝓡 n) N} 
omit [SigmaCompactSpace M] [T2Space N]
open FormPower
variable {l : ℕ} {L : TangentJ (𝓡 B.d) B.X}


namespace PointedComparison
variable (C : PointedComparison G x H y ε) {G' : SmoothRiemannianMetric (𝓡 n) M}

omit [T2Space M] in
theorem sheet_motion (B : LeafProduct H) {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hs : ∀ t z, B.leaf (γ t) z ∈ C.V) :
    ContMDiff ((𝓘(ℝ)).prod (𝓡 B.d)) (𝓡 n) ∞
      (fun p : ℝ × B.X => C.sheet B (γ p.1) (hs p.1) p.2) := by
  let f : ℝ × B.X → C.V := fun p => ⟨B.leaf (γ p.1) p.2,hs p.1 p.2⟩
  have hf : ContMDiff ((𝓘(ℝ)).prod (𝓡 B.d)) (𝓡 n) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff C.V f).mp
    exact B.e.contMDiff.comp (contMDiff_snd.prodMk
      (contMDiff_snd.comp (B.e.symm.contMDiff.comp (hγ.comp contMDiff_fst))))
  exact contMDiff_subtype_val.comp (C.φ.symm.contMDiff.comp hf)

theorem sheet_period_region (k : IsKahler G' J) (hL : IsKahler B.g L) (hd : 2*l = B.d)
    {V : Set N} (ho : IsOpen V) (hc : IsPreconnected V)
    (hs : ∀ q ∈ V, ∀ z, B.leaf q z ∈ C.V) {p q : N} (hp : p ∈ V) (hq : q ∈ V) :
    period hL hd G' J (C.sheet B p (hs p hp)) =
      period hL hd G' J (C.sheet B q (hs q hq)) := by
  let U : TopologicalSpace.Opens N := ⟨V,ho⟩
  let W (a : U) := period hL hd G' J (C.sheet B a.val (hs _ a.property))
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  apply constant_on_arcs (n := n) W _ ⟨p,hp⟩ ⟨q,hq⟩
  intro γ hγ
  have hγ' : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (fun t => (γ t).val) := contMDiff_subtype_val.comp hγ
  exact period_homotopy hL hd k (C.sheet_motion B hγ' (fun t => hs _ (γ t).property)) 0 1

end PointedComparison

end Paper
end AncientKRF
end
