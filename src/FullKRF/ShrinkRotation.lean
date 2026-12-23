import FullKRF.RealSplit
import KRFRank.RotationSplit
import KRFFactor.Restrict
import KRFHarnack.Frame
import KRFSplitting.RicciNull
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature

/-! # The complex structure preserves the positive Ricci factor of a split shrinker -/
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

open Factor
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace CompactShrink
variable (C : CompactShrink.{u} n) {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "Iₚ" => ModelWithCorners.prod (𝓡 n) (𝓡 m)

theorem rotation {U : TangentJ Iₚ (C.X × V)}
    (hk : IsKahler (C.g.prod euclideanMetric) U) (x : C.X × V)
    (v : TangentSpace Iₚ x) : U x (v.1,0) = ((U x v).1,0) := by
  have hv (w : V) : (U x (0,w)).1 = 0 := by
    have hh := hk.ricci_J_diag x (0,w)
    rw [ricciTensor_productMetric,ricciTensor_productMetric,
      euclideanMetric_ricciTensor,euclideanMetric_ricciTensor,add_zero,add_zero] at hh
    by_contra hn
    apply (C.positive x.1 _ hn).ne'
    exact hh.trans (by simp)
  apply Prod.ext
  · have he : v = (v.1,0) + (0,v.2) := by
      apply Prod.ext
      · exact (add_zero v.1).symm
      exact (zero_add v.2).symm
    have hh := congrArg Prod.fst (congrArg (U x) he)
    rw [map_add,Prod.fst_add,hv,add_zero] at hh
    exact hh.symm
  let w : V := (U x (v.1,0)).2
  have hh := Harnack.kahler_skew hk x (v.1,0) (0,w)
  rw [SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner,hv] at hh
  have hz : (euclideanMetric (E := V)).inner x.2 w w = 0 := by
    simpa [w] using hh
  exact Classical.byContradiction fun hn => ((euclideanMetric (E := V)).pos x.2 w hn).ne' hz

theorem complex_split {U : TangentJ Iₚ (C.X × V)}
    (hk : IsKahler (C.g.prod euclideanMetric) U) :
    ∃ K : TangentJ (𝓡 n) C.X, IsKahler C.g K := by
  obtain ⟨p⟩ := (inferInstance : Nonempty C.X)
  obtain ⟨A,B,hAB⟩ := split_rotation hk (C.rotation hk) p (0:V)
  exact ⟨A,kahler_left hk hAB 0⟩

end CompactShrink

omit [SigmaCompactSpace M] [T2Space M] in
theorem ShrinkSplitting.kahler {f : C^∞⟮𝓡 n,M;ℝ⟯} (S : ShrinkSplitting G f)
    (hk : IsKahler G J) : ∃ K : TangentJ (𝓡 S.k) S.C.X, IsKahler S.C.g K := by
  have hu := Descent.kahler_cross S.iso hk
  rw [S.metric] at hu
  exact S.C.complex_split hu

end Paper
end AncientKRF
end
