import FullKRF.TopGenerator
import FullKRF.ShrinkQuotient
import FullKRF.EuclideanDeck

/-! # Noncontractibility of every positive-dimensional compact slice in Theorem 2.15 -/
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
namespace Soul
open ContinuousMap

/-- A contraction of the projected slice would lift and then project
onto a contraction of the compact factor itself. -/
theorem slice_obstruction {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ConnectedSpace X] {q : X × Y → Z} (hq : IsCoveringMap q)
    (p : Y) (hc : ¬ ContractibleSpace X) :
    ¬ (⟨fun x : X => q (x,p),hq.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : ContinuousMap X Z).Nullhomotopic := by
  rintro ⟨z,⟨H⟩⟩
  let f : ContinuousMap X (X × Y) := ⟨fun x => (x,p),continuous_id.prodMk continuous_const⟩
  have h₀ (x : X) : H.toContinuousMap (0,x) = q (f x) := H.apply_zero x
  let K := hq.liftHomotopy H.toContinuousMap f h₀
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have h₁ (x : X) : q (K (1,x)) = z :=
    (congrFun (hq.liftHomotopy_lifts H.toContinuousMap f h₀) (1,x)).trans (H.apply_one x)
  have hconst (x : X) : K (1,x) = K (1,x₀) :=
    hq.const_of_comp (K.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s t => (h₁ s).trans (h₁ t).symm) x x₀
  apply hc
  apply (contractible_iff_id_nullhomotopic X).mpr
  refine ⟨(K (1,x₀)).1,⟨{
    toFun := fun z => (K z).1
    continuous_toFun := K.continuous.fst
    map_zero_left := fun x => congrArg Prod.fst (hq.liftHomotopy_zero _ f h₀ x)
    map_one_left := fun x => congrArg Prod.fst (hconst x) }⟩⟩

end Soul

omit [T2Space M] [SigmaCompactSpace M]
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

def ShrinkCover.slice (P : ShrinkCover G f) (p : EuclideanSpace ℝ (Fin P.m)) :
    ContinuousMap P.C.X M :=
  ⟨fun x => P.projection (x,p),P.cover.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem ShrinkCover.essential (P : ShrinkCover G f) (hk : P.k ≠ 0)
    (p : EuclideanSpace ℝ (Fin P.m)) : ¬ (P.slice p).Nullhomotopic :=
  Soul.slice_obstruction P.cover p (not_contractible_compact hk)

theorem RealPresentation.essential (P : RealPresentation G) (hk : P.k ≠ 0)
    (p : P.V) :
    ¬ (⟨fun x : P.N.X => P.projection (x,p),P.cover.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : ContinuousMap P.N.X M).Nullhomotopic :=
  Soul.slice_obstruction P.cover p (not_contractible_compact hk)

end Paper
end AncientKRF
end
