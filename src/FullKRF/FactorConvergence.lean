import FullKRF.FactorLimit

/-! # Smooth comparison charts and full convergence in the positive branch -/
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


namespace PointedFactor

structure Convergence (Q : ℕ → PointedFactor.{u} n κ) (P : FactorLimit.{u} n κ) where
  chart : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) P.X (Q i).X ∞
  base : ∀ i, P.p ∈ (chart i).source
  center : ∀ i, chart i P.p = (Q i).p
  targets : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    riemannianClosedBallOf (Q i).g (Q i).p R ⊆ (chart i).target
  G : ℕ → SmoothRiemannianMetric (𝓡 n) P.X
  L : ℕ → TangentJ (𝓡 n) P.X
  metric : MetricCInfConvergenceOnCompacts G P.g P.g
  complex : Parallel.SmoothCharts L P.J
  pull : ∀ K : Set P.X, IsCompact K → ∀ᶠ i in atTop,
    ∃ U : Set P.X, IsOpen U ∧ K ⊆ U ∧ U ⊆ (chart i).source ∧
      ∀ x ∈ U, let D := mfderiv (𝓡 n) (𝓡 n) (chart i) x;
        (∀ v w, (G i).inner x v w = (Q i).g.inner (chart i x) (D v) (D w)) ∧
        (∀ v, D (L i x v) = (Q i).J (chart i x) (D v))

  scalar : Tendsto (fun i => (Q i).scalar) atTop (𝓝 P.scalar)

variable {Q : ℕ → PointedFactor.{u} n κ} {P : FactorLimit.{u} n κ}

def Convergence.subseq (c : Convergence Q P) {σ : ℕ → ℕ} (h : StrictMono σ) :
    Convergence (Q ∘ σ) P where
  chart i := c.chart (σ i)
  base i := c.base (σ i)
  center i := c.center (σ i)
  targets R hR := h.tendsto_atTop.eventually (c.targets R hR)
  G := c.G ∘ σ
  L := c.L ∘ σ
  metric := c.metric.comp_subseq h
  complex := c.complex.comp_subseq h
  pull K hK := h.tendsto_atTop.eventually (c.pull K hK)
  scalar := c.scalar.comp h.tendsto_atTop

theorem Convergence.entire (c : Convergence Q P) (hp : 0 < P.scalar) :
    ∀ᶠ i in atTop, ∃ e : P.X ≃ₘ⟮𝓡 n,𝓡 n⟯ (Q i).X,
      ⇑e = ⇑(c.chart i) ∧ e P.p = (Q i).p ∧
      ∀ x, let D := mfderiv (𝓡 n) (𝓡 n) e x;
        (∀ v w, (c.G i).inner x v w = (Q i).g.inner (e x) (D v) (D w)) ∧
        (∀ v, D (c.L i x v) = (Q i).J (e x) (D v)) := by
  let : CompactSpace P.X := P.compact hp
  filter_upwards [c.pull univ isCompact_univ] with i hi
  obtain ⟨U,_,hu,hd,hm⟩ := hi
  obtain ⟨e,he⟩ := Backward.onto_compact (c.chart i) (hu.trans hd)
  refine ⟨e,he,?_,?_⟩
  · rw [he]
    exact c.center i
  · rw [he]
    exact fun x => hm x (hu (mem_univ _))

theorem extract (Q : ℕ → PointedFactor.{u} n κ) :
    ∃ (σ : ℕ → ℕ) (P : FactorLimit.{u} n κ), StrictMono σ ∧
      Nonempty (Convergence (Q ∘ σ) P) := by
  let : NeZero n := (Q 0).nz
  obtain ⟨c⟩ := (sequence Q).extract
  obtain ⟨ψ,hψ,hJ⟩ := c.structures
  obtain ⟨G,hG,hg⟩ := c.local_pullbacks (le_refl 0)
  refine ⟨c.index ∘ ψ,limit Q c,c.increasing.comp hψ,
    ⟨⟨fun i => c.chart (ψ i),fun i => c.maps.base_mem (c.ψ (ψ i)),fun i => c.center (ψ i),?_,
      G ∘ ψ,c.pulledJ ∘ ψ,hG.comp_subseq hψ,hJ,?_,
      (tendsto_scalar Q c).comp hψ.tendsto_atTop⟩⟩⟩
  · intro R hR
    exact (c.strict.comp hψ).tendsto_atTop.eventually (c.targets R hR)
  · intro K hK
    filter_upwards [hψ.tendsto_atTop.eventually (hg K hK)] with i hi
    obtain ⟨_,U,ho,hK',hs,_,hm,hj⟩ := hi
    exact ⟨U,ho,hK',hs,fun x hx => ⟨hm x hx,hj x hx⟩⟩

end PointedFactor

end Paper
end AncientKRF
end
