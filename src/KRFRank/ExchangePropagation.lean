import KRFRank.DoubleIsometry
import KRFRank.ExchangeBlocks

/-! # Propagating an exchange isometry on a complete ancient κ-solution -/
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

namespace Rectangles
variable {m : M → M → M}

local notation "I₂" => ModelWithCorners.prod (𝓡 n) (𝓡 n)
variable {k j : ℕ}
local notation "I₄" => ModelWithCorners.prod (𝓡 k) (𝓡 j)

variable {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin j)) X] [IsManifold (𝓡 j) ∞ X] [T2Space X]
  {e : (N × X) ≃ₘ⟮(𝓡 k).prod (𝓡 j),𝓡 n⟯ M}

open Factor

theorem RectangleLaw.later [NeZero n] [SigmaCompactSpace M] [ConnectedSpace M]
    {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ a b : ℝ}
    (h : RectangleLaw m) (hs : F.KappaSolution J κ) (hab : a ≤ b) (hb : b ≤ 0)
    (hi : Rigid ((F.S.metric a).prod (F.S.metric a)) (exchange m)) :
    Rigid ((F.S.metric b).prod (F.S.metric b)) (exchange m) := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have he := hs.double_isometry hab hb (h.diffeo hi) (h.isometry hi)
  intro x
  refine ⟨(hi x).1,fun u v => ?_⟩
  have he' := congrArg (fun g => g.inner x u v) he
  rw [pullbackMetricCross_inner] at he'
  exact he'.symm

def coordEnd (m : M → M → M) (p : M) : En →L[ℝ] En :=
  mfderiv I₁ I₁ (fun x => m x p) p

omit [IsManifold (𝓡 k) ∞ N] [T2Space N] [IsManifold (𝓡 j) ∞ X] [T2Space X] in
theorem coordEnd_apply (hi : Rigid (g.prod g) (exchange m))
    (he : ∀ x y, m (e x) (e y) = e (x.1,y.2)) (z : N × X) (v : TangentSpace I₄ z) :
    coordEnd m (e z) (mfderiv I₄ I₁ e z v) = mfderiv I₄ I₁ e z (v.1,0) := by
  let f := fun x => m x (e z)
  let l : N × X → N × X := Prod.map id (fun _ => z.2)
  have hf : MDifferentiable I₁ I₁ f :=
    mdifferentiable_fst.comp ((hi.smooth.mdifferentiable (by simp)).comp
      (mdifferentiable_id.prodMk mdifferentiable_const))
  have hl : MDifferentiable I₄ I₄ l := mdifferentiable_fst.prodMk mdifferentiable_const
  have hd := e.contMDiff.mdifferentiable (by simp)
  have hh : f ∘ e = e ∘ l := funext fun x => he x z
  have hq := congrArg (fun a : N × X → M => mfderiv I₄ I₁ a z v) hh
  dsimp only at hq
  rw [mfderiv_comp_apply z (hf _) (hd _),mfderiv_comp_apply z (hd _) (hl _)] at hq
  dsimp only [l] at hq
  rw [mfderiv_prodMap mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const] at hq
  exact hq

end Rectangles
end AncientKRF
end
