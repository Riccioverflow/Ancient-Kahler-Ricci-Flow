import FullKRF.ProductMarking
import FullKRF.UniformFactor
import FullKRF.PointedFactor

/-! # Induced uniform solutions on the actual marked product leaves -/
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

variable {m : ℕ}
namespace MarkedFactors
omit [SigmaCompactSpace M] [T2Space M]
variable (D : MarkedFactors G J m)

theorem le_one (i : Fin D.count) : D.s i ≤ 1 :=
  (Finset.single_le_sum (f := D.s) (fun j _ => (D.pos j).le)
    (Finset.mem_univ i)).trans_eq D.sum

def HasFlows (D : MarkedFactors G J m) (b : ℝ) : Prop :=
  ∀ i, ∃ H : AncientFlow (𝓡 (D.B i).d) (D.B i).X,
    H.S.metric 0 = (D.B i).g ∧ H.KappaSolution (D.K i) b ∧
      ∀ x, H.S.scalar 0 x = D.s i

end MarkedFactors

theorem marked_noncollapse (m : ℕ) (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
        {H : SmoothRiemannianMetric (𝓡 n) M} {J : TangentJ (𝓡 n) M}
        {D : MarkedFactors H J m}, ProductMarking J m κ D → D.HasFlows b := by
  obtain ⟨b,hb,h⟩ := uniform_factor_noncollapse.{u} m hκ
  refine ⟨b,hb,?_⟩
  intro n X _ _ _ _ _ H K D hD
  cases hD with
  | mk F P nc hs S hd j hj =>
    intro i
    exact ⟨(S.factor i).F,rfl,h P nc hs S i,(S.factor i).constant⟩

namespace MarkedFactors
variable {D : MarkedFactors G J m}
  (hd : ProductMarking J m κ D) (h : D.HasFlows b) (p : M) (i : Fin D.count)

def pointed : PointedFactor.{u} (D.B i).d b where
  lower := (D.einstein i).lower
  X := (D.B i).X
  F := (h i).choose
  J := D.K i
  sol := (h i).choose_spec.2.1
  p := ((D.B i).e.symm p).1
  irr := by rw [(h i).choose_spec.1]; exact (hd.irreducible i).1
  upper := ((h i).choose_spec.2.2 _).trans_le (D.le_one i)

theorem pointed_scalar : (pointed hd h p i).scalar = D.s i :=
  (h i).choose_spec.2.2 _

theorem pointed_metric : (pointed hd h p i).g = (D.B i).g :=
  (h i).choose_spec.1

def factorAt {d : ℕ} (he : (D.B i).d = d) : PointedFactor.{u} d b :=
  he ▸ pointed hd h p i

theorem factorAt_scalar {d : ℕ} (he : (D.B i).d = d) :
    (factorAt hd h p i he).scalar = D.s i := by
  subst d
  exact pointed_scalar hd h p i

end MarkedFactors

end Paper
end AncientKRF
end
