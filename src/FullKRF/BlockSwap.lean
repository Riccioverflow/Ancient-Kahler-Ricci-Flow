import FullKRF.BlockSplitting
import KRFRank.LeftSoliton

/-! # Interchanging two factors and restricting the holomorphicity equation -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
namespace CompactBlock.Split
variable {C A B : CompactBlock.{u}} (s : Split C A B)

def swap : Split C B A where
  dim := (Nat.add_comm _ _).trans s.dim
  e := (Diffeomorph.prodComm (𝓡 B.d) (𝓡 A.d) B.X A.X ∞).trans s.e
  metric := by
    intro t ht
    rw [← pullbackMetricCross_trans,s.metric t ht,Factor.swap_isometry]
  holomorphic := by
    let τ := Diffeomorph.prodComm (𝓡 B.d) (𝓡 A.d) B.X A.X ∞
    let I := (𝓡 B.d).prod (𝓡 A.d)
    let R := (𝓡 A.d).prod (𝓡 B.d)
    intro x v
    have hτ (w : TangentSpace I x) : mfderiv I R τ x w = (w.2,w.1) := by
      have hd : mfderiv I R (Prod.swap : B.X × A.X → A.X × B.X) x =
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin B.d)) (EuclideanSpace ℝ (Fin A.d))).prod
            (ContinuousLinearMap.fst ℝ _ _) := by
        exact (mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst).trans
          (by rw [mfderiv_snd,mfderiv_fst]; rfl)
      change mfderiv I R Prod.swap x w = _
      rw [hd]
      rfl
    change mfderiv I (𝓡 C.d) (s.e ∘ τ) x (B.J x.1 v.1,A.J x.2 v.2) =
      C.J (s.e (τ x)) (mfderiv I (𝓡 C.d) (s.e ∘ τ) x v)
    rw [mfderiv_comp_apply x (s.e.contMDiff.mdifferentiableAt (by simp))
      (τ.contMDiff.mdifferentiableAt (by simp)),mfderiv_comp_apply x
      (s.e.contMDiff.mdifferentiableAt (by simp)) (τ.contMDiff.mdifferentiableAt (by simp)),hτ,hτ]
    exact s.holomorphic (τ x) (v.2,v.1)

theorem left_hol (b : B.X) (x : A.X) (v : TangentSpace (𝓡 A.d) x) :
    mfderiv (𝓡 A.d) (𝓡 C.d) (fun a => s.e (a,b)) x (A.J x v) =
      C.J (s.e (x,b)) (mfderiv (𝓡 A.d) (𝓡 C.d) (fun a => s.e (a,b)) x v) := by
  have hi : MDifferentiableAt (𝓡 A.d) ((𝓡 A.d).prod (𝓡 B.d))
      (fun a : A.X => (a,b)) x := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hm := mfderiv_comp x (s.e.contMDiff.mdifferentiable (by simp) _) hi
  rw [mfderiv_prod_left] at hm
  have hj := s.holomorphic (x,b) (v,0)
  rw [map_zero] at hj
  change mfderiv _ _ (s.e ∘ fun a => (a,b)) x _ =
    C.J _ (mfderiv _ _ (s.e ∘ fun a => (a,b)) x _)
  rw [hm]
  exact hj

end CompactBlock.Split

end Paper
end AncientKRF
end
