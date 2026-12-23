import KRFRank.LeafAtlas

/-! # Differentials of the leaf retractions at their fixed points -/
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
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] 

open TwoPlanes Rectangles
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

namespace TwoPlanes.TangentReflection
variable {D : TangentReflection g} {c : ℝ} {m : M → M → M}

local notation "I₂" => ModelWithCorners.prod (𝓡 n) (𝓡 n)
variable {k j : ℕ}
local notation "I₄" => ModelWithCorners.prod (𝓡 k) (𝓡 j)

variable {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin j)) X] [IsManifold (𝓡 j) ∞ X] [T2Space X]
  {e : (N × X) ≃ₘ⟮(𝓡 k).prod (𝓡 j),𝓡 n⟯ M}

open Factor
namespace MetricProduct

theorem differential (h : D.MetricProduct c m) (x : M) (v : En) :
    mfderiv I₁ I₁ (fun y => m y x) x v = D.project c x v := by
  obtain ⟨f,hf,he,hd,ho⟩ := h.first x
  let a := fun y => m y x
  let L := D.project c x
  have hq : a ∘ f =ᶠ[𝓝 (0 : En)] f ∘ L := ho
  have hdq : (mfderiv I₁ I₁ (a ∘ f) 0 : En →L[ℝ] En) = mfderiv I₁ I₁ (f ∘ L) 0 := hq.mfderiv_eq
  have hu := DFunLike.congr_fun hdq v
  have hL : MDifferentiable I₁ I₁ L := (show ContMDiff I₁ I₁ ∞ L from L.contDiff.contMDiff).mdifferentiable (by simp)
  have hf' : MDifferentiableAt I₁ I₁ f 0 := f.mdifferentiableAt (by simp) hf
  have hfL : MDifferentiableAt I₁ I₁ f (L 0) := by rw [map_zero]; exact hf'
  have ha : MDifferentiable I₁ I₁ a := (h.smooth_proj x).mdifferentiable (by simp)
  erw [mfderiv_comp_apply _ (ha _) hf',
    mfderiv_comp_apply _ hfL (hL 0),map_zero,hd,he] at hu
  have hl : mfderiv I₁ I₁ L 0 v = L v := by erw [mfderiv_eq_fderiv,L.fderiv]; rfl
  exact hu.trans hl

omit [IsManifold (𝓡 k) ∞ N] [T2Space N] [IsManifold (𝓡 j) ∞ X] [T2Space X] in
theorem left_deriv (h : D.MetricProduct c m)
    (he : ∀ x y, m (e x) (e y) = e (x.1,y.2)) (z : N × X) (v : TangentSpace I₄ z) :
    D.project c (e z) (mfderiv I₄ I₁ e z v) = mfderiv I₄ I₁ e z (v.1,0) := by
  let l : N × X → N × X := Prod.map id (fun _ => z.2)
  let a := fun y => m y (e z)
  have hl : MDifferentiable I₄ I₄ l := mdifferentiable_fst.prodMk mdifferentiable_const
  have ha : MDifferentiable I₁ I₁ a := (h.smooth_proj _).mdifferentiable (by simp)
  have hf := e.contMDiff.mdifferentiable (by simp)
  have hh : a ∘ e = e ∘ l := funext fun y => he y z
  have hu := congrArg (fun f => (mfderiv I₄ I₁ f z v : En)) hh
  rw [mfderiv_comp_apply z (ha _) (hf z),mfderiv_comp_apply z (hf _) (hl z)] at hu
  dsimp only [l] at hu
  rw [mfderiv_prodMap mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const] at hu
  exact (h.differential _ _).symm.trans hu

end MetricProduct
end TwoPlanes.TangentReflection
end AncientKRF
end
