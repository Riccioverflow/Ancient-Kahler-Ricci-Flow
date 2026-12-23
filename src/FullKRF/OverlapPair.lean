import FullKRF.TransitionControl
import FullKRF.MarkedOverlap
import FullKRF.ProductCompactness

/-! # Pointed model pairs recording exactly the data at an overlap -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


namespace Overlap
variable {m : ℕ} {ε : ℝ}

structure Pair (n m : ℕ) (κ ε : ℝ) where
  M : Type u
  [top : TopologicalSpace M]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [smooth : IsManifold (𝓡 n) ∞ M]
  [sep : T2Space M]
  [sigma : SigmaCompactSpace M]
  G : SmoothRiemannianMetric (𝓡 n) M
  J : TangentJ (𝓡 n) M
  kahler : IsKahler G J
  x : M
  y : M
  z : M
  P : MarkedChart G J x m κ ε
  Q : MarkedChart G J y m κ ε
  left : ProductMarking P.D.K m κ P.P
  right : ProductMarking Q.D.K m κ Q.P
  overlap : z ∈ P.W ∩ Q.W

attribute [instance] Pair.top Pair.charts Pair.smooth Pair.sep Pair.sigma

namespace Pair
variable (p : Pair.{u} n m κ ε)

def swap : Pair.{u} n m κ ε where
  M := p.M
  G := p.G
  J := p.J
  kahler := p.kahler
  x := p.y
  y := p.x
  z := p.z
  P := p.Q
  Q := p.P
  left := p.right
  right := p.left
  overlap := ⟨p.overlap.2,p.overlap.1⟩

def source : PointedModel.{u} n m κ where
  X := p.P.D.Y
  H := p.P.D.H
  J := p.P.D.K
  model := p.P.D.model
  p := p.P.image p.z

abbrev target := p.swap.source
abbrev map := p.P.transition p.Q

theorem base : p.map p.source.p = p.target.p := p.P.transition_center p.Q p.overlap.1

include p in
theorem dim : n = 2*m := p.P.D.model.dim

def Matched (a r : ℝ) := p.P.Matching p.Q p.z a r

end Pair

structure Sequence (n m : ℕ) (κ : ℝ) where
  err : ℕ → ℝ
  good : ∀ i, Small n m (err i)
  tends : Tendsto err atTop (𝓝[>] 0)
  entry : ∀ i, Pair.{u} n m κ (err i)

theorem uniform (h : ∀ a r : ℝ, 0 < a → a < 1 → 0 < r →
    ∀ q : Sequence.{u} (2*m) m κ, ∃ i, (q.entry i).Matched a r) :
    OverlapMatching.{u} m κ := by
  intro a r ha ha' hr
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : Pair.{u} (2*m) m κ ε, p.Matched a r := by
    by_contra hf
    have hh : ∃ᶠ ε in 𝓝[>] (0:ℝ), Small (2*m) m ε ∧
        ∃ p : Pair.{u} (2*m) m κ ε, ¬ p.Matched a r := by
      have ht := (show ∃ᶠ ε in 𝓝[>] (0:ℝ),
        ¬ ∀ p : Pair.{u} (2*m) m κ ε, p.Matched a r from not_eventually.mp hf)
      exact (ht.and_eventually (small (2*m) m)).mono (fun _ h => ⟨h.2,not_forall.mp h.1⟩)
    obtain ⟨e,ht,he⟩ := exists_seq_forall_of_frequently hh
    choose p hp using fun i => (he i).2
    obtain ⟨i,hi⟩ := h a r ha ha' hr ⟨e,fun i => (he i).1,ht,p⟩
    exact hp i hi
  obtain ⟨b,hb,hh⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp he
  refine ⟨b/2,by positivity,?_⟩
  intro ε hε hb' n hn M _ _ _ _ _ G J hk x y P Q hP hQ z hz
  subst n
  exact hh (show ε ∈ Ioo (0:ℝ) b from ⟨hε,by linarith⟩)
    ⟨M,G,J,hk,x,y,z,P,Q,hP,hQ,hz⟩

end Overlap

end Paper
end AncientKRF
end
