import FullKRF.LeafTube
import FullKRF.ComplexFrame

/-! # Pulling back the metric and Kähler form to a model leaf -/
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

namespace LeafProduct
omit [SigmaCompactSpace M] [T2Space M]
variable (P : LeafProduct G) (q : M) (x : P.X) (v w : TangentSpace (𝓡 P.d) x)

theorem leaf_smooth : ContMDiff (𝓡 P.d) (𝓡 n) ∞ (P.leaf q) :=
  P.e.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

theorem leaf_diff :
    mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) x v =
      mfderiv ((𝓡 P.d).prod (𝓡 P.l)) (𝓡 n) P.e (x,(P.e.symm q).2)
        (v,(0 : TangentSpace (𝓡 P.l) (P.e.symm q).2)) := by
  change mfderiv (𝓡 P.d) (𝓡 n) (P.e ∘ fun z : P.X => (z,(P.e.symm q).2)) x v = _
  have hi : MDifferentiableAt (𝓡 P.d) ((𝓡 P.d).prod (𝓡 P.l))
      (fun z : P.X => (z,(P.e.symm q).2)) x := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hh := mfderiv_comp x (P.e.contMDiff.mdifferentiable (by simp) _) hi
  rw [mfderiv_prod_left] at hh
  rw [hh]
  rfl

theorem leaf_isometric :
    G.inner (P.leaf q x) (mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) x v)
      (mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) x w) = P.g.inner x v w := by
  let y := (P.e.symm q).2
  have he := congrArg (fun H : SmoothRiemannianMetric ((𝓡 P.d).prod (𝓡 P.l)) (P.X × P.Z) => H.inner (x,y)
    (v,(0 : TangentSpace (𝓡 P.l) y)) (w,(0 : TangentSpace (𝓡 P.l) y))) P.metric
  rw [pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner] at he
  rw [P.leaf_diff,P.leaf_diff]
  simp only [map_zero,add_zero] at he
  exact he

def Holomorphic (K : TangentJ (𝓡 P.d) P.X) (J : TangentJ (𝓡 n) M) : Prop :=
  ∀ q x v, mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) x (K x v) =
    J (P.leaf q x) (mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) x v)

theorem leaf_form {K : TangentJ (𝓡 P.d) P.X} (h : P.Holomorphic K J) :
    FormPower.form G J (P.leaf q x) (mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) x v)
      (mfderiv (𝓡 P.d) (𝓡 n) (P.leaf q) x w) = FormPower.form P.g K x v w := by
  rw [FormPower.form_apply,← h q x v,P.leaf_isometric]
  rfl

end LeafProduct

end Paper
end AncientKRF
end
