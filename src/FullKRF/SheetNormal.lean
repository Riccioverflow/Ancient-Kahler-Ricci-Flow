import FullKRF.LeafNormal
import FullKRF.SheetMetric

/-! # The complementary derivative is small and the projected leaf is uniformly close -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}
namespace Interior
variable {p : Interior.{u} n m κ ε} {i : Fin p.P.P.count} {j : Fin p.Q.P.count}
    {δ a r : ℝ}
namespace Sheet
variable (D : Sheet p i)

def normal (j : Fin p.Q.P.count) : (p.P.P.B i).X → (p.Q.P.B j).Z :=
  (p.Q.P.B j).other ∘ D.map

theorem normal_smooth (j : Fin p.Q.P.count) :
    ContMDiff (𝓡 (p.P.P.B i).d) (𝓡 (p.Q.P.B j).l) ∞ (D.normal j) :=
  (p.Q.P.B j).other_smooth.comp D.smooth

theorem normal_bound (hs : ∀ u, (D.point u).Strong i j δ)
    (u : (p.P.P.B i).X) (v : Space (p.P.P.B i).d) :
    (p.Q.P.B j).h.inner (D.normal j u)
      (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 (p.Q.P.B j).l) (D.normal j) u v)
      (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 (p.Q.P.B j).l) (D.normal j) u v) ≤
      2*δ * (p.P.P.B i).g.inner u v v := by
  have eq : (D.point u).part i j v =
      (p.Q.P.B j).g.inner ((p.Q.P.B j).e.symm (D.map u)).1
        ((p.Q.P.B j).pr (D.map u) (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 n) D.map u v))
        ((p.Q.P.B j).pr (D.map u) (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 n) D.map u v)) := by
    let Z : p.Q.D.Y → Space n → ℝ := fun y w =>
      (p.Q.P.B j).g.inner ((p.Q.P.B j).e.symm y).1 ((p.Q.P.B j).pr y w) ((p.Q.P.B j).pr y w)
    exact congrArg₂ Z (D.at_target u).symm (D.deriv u v)
  have ht := (hs u).upper v
  have hl := (hs u).lower v
  have hh := (D.ambient_metric u v).symm.trans_le
    (ht.trans_eq (congrArg ((1+δ) * ·) (D.source_metric u v v)))
  have hl' := (congrArg ((1-δ) * ·) (D.source_metric u v v).symm).trans_le (hl.trans_eq eq)
  have hder := mfderiv_comp_apply u ((p.Q.P.B j).other_smooth.mdifferentiableAt (by simp))
    (D.smooth.mdifferentiableAt (by simp)) v
  refine (congrArg (fun z : Space (p.Q.P.B j).l =>
    (p.Q.P.B j).h.inner (D.normal j u) z z) hder).trans_le ?_
  refine ((p.Q.P.B j).other_metric (D.map u)
    (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 n) D.map u v)).trans_le ?_
  exact (sub_le_sub hh hl').trans_eq (by ring)

theorem close (ha : 0 < a) (hi : a ≤ p.P.P.s i) (hδ : 0 < δ)
    (hd : Real.sqrt (2*δ) * leafDiameter m a < r)
    (hs : ∀ u, (D.point u).Strong i j δ) (u : (p.P.P.B i).X) :
    D.map u ∈ riemannianBallOf p.Q.D.H
      ((p.Q.P.B j).leaf p.tgt.model.p (D.toFactor j u)) r := by
  let x := p.P.P.proj i p.src.model.p
  have h := riemannianEDistOf_map_le_sqrt_mul_of_inner_le (p.Q.P.B j).h (p.P.P.B i).g
    (D.normal j) (D.normal_smooth j) (show 0 < 2*δ by positivity) (D.normal_bound hs) x u
  have he := (p.Q.P.B j).other_dist p.tgt.model.p (D.map u)
  have hx : D.normal j x = (p.Q.P.B j).other p.tgt.model.p :=
    congrArg (p.Q.P.B j).other D.map_start
  rw [hx] at h
  apply he.trans_lt
  apply h.trans_lt
  apply (mul_le_mul_right ((p.P.P.einstein i).small ha hi x u) _).trans_lt
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (leafDiameter_nonneg _ _))).mpr hd

end Sheet
end Interior
end Overlap

end Paper
end AncientKRF
end
