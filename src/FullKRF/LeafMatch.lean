import FullKRF.MarkedLeaf
import FullKRF.ChartHomotopy
import FullKRF.OrientedChange

/-! # A close oriented identification yields a smooth homotopy and equal periods -/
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
variable {m : ℕ} {a ε : ℝ} {x y z : M}
open FormPower
namespace MarkedChart
omit [SigmaCompactSpace M]

open ShortArc
open DifferentialGeometry.Topology
variable {P : MarkedChart G J x m κ ε} {Q : MarkedChart G J y m κ ε}
    {i : Fin P.P.count} {j : Fin Q.P.count} {r : ℝ}
    {S : P.Leaf i} {T : Q.Leaf j}


/-- Data at the overlap point used from Lemma 3.10. The diffeomorphism e
is measured in the model metric. It need not realize the scale isometry. -/
structure NearMatch (S : P.Leaf i) (T : Q.Leaf j) (r : ℝ) where
  same : P.SameMetric Q i j
  e : (P.P.B i).X ≃ₘ⟮𝓡 (P.P.B i).d,𝓡 (Q.P.B j).d⟯ (Q.P.B j).X
  oriented : Oriented (P.P.kahler i) (P.P.dim i) (Q.P.B j).g (Q.P.K j) e
  domain : ∀ u, S.map u ∈ Q.D.C.U
  close : ∀ u, (Q.D.C.φ ⟨S.map u,domain u⟩).val ∈ riemannianBallOf Q.D.H
    ((Q.P.B j).leaf (Q.D.C.φ T.base).val (e u)) r

namespace NearMatch

variable (B : NearMatch S T r)

def identification : ContinuousMap (P.P.B i).X (Q.P.B j).X :=
  ⟨B.e,B.e.continuous⟩

theorem smooth_join (D : NormalData Q.D.H r) (hr : r ≤ 1)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a) (hj : a ≤ Q.P.s j) :
    SmoothJoin n (P.P.B i).d (T.map ∘ B.e) S.map := by
  apply Q.D.C.short_join D S.smooth (T.smooth.comp B.e.contMDiff) B.domain
    (fun u => T.in_chart (B.e u))
  · intro u
    simp only [Function.comp_apply,T.image]
    exact B.close u
  · intro u
    simp only [Function.comp_apply,T.image]
    exact T.buffer ha hs hj _ hr

include B in
theorem period_base (D : NormalData Q.D.H r) (hr : r ≤ 1)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a) (hj : a ≤ Q.P.s j) (k : IsKahler G J) :
    P.atPoint i S.base = Q.atPoint j T.base := by
  have hd : 2 * P.P.L i = (Q.P.B j).d := by rw [B.same.dim,Q.P.dim]
  have he := (B.smooth_join D hr ha hs hj).period_eq (P.P.kahler i) (P.P.dim i) k
  rw [← S.period_map,← T.period_map,← he]
  rw [B.oriented.period_comp (Q.P.kahler j) hd G J T.smooth]
  revert hd
  rw [B.same.dim]
  intro
  rfl

theorem base_homotopy (D : NormalData Q.D.H r) (hr : r ≤ 1)
    (ha : 0 < a) (hs : ε ≤ tubeThreshold m a) (hj : a ≤ Q.P.s j) :
    S.map.Homotopic (T.map.comp B.identification) :=
  ((B.smooth_join D hr ha hs hj).homotopic
    (T.map.continuous.comp B.e.continuous) S.map.continuous).symm

end NearMatch
end MarkedChart

end Paper
end AncientKRF
end
