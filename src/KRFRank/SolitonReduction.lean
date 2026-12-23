import KRFRank.SolitonObstruction

/-! # Reduction of the compact case to a single shrinking soliton slice -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false


open Symmetry Product TwoPlanes
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

variable [CompactSpace M]

theorem soliton_failure_of_slice (h : F.KappaSolution J κ)
    {t σ : ℝ} (ht : t < 0) (hσ : 0 < σ) {f : C^∞⟮𝓡 n,M;ℝ⟯}
    (hs : gradientRicciSoliton (F.S.metric t) f σ)
    (hn : hamiltonNormalized (F.S.metric t) f σ)
    (hp : ¬ ParallelCurvature (F.S.metric t)) :
    SolitonFailure.{u} n := by
  let : SimplyConnectedSpace M := h.simply_of_compact
  let C : RicciFactor.{u} n κ :=
    { N := M, flow := F, complex := J, solution := h, positive := h.compact_ricci_positive }
  exact ⟨κ,C,(inferInstance : CompactSpace M),t,ht,σ,hσ,f,hs,hn,hp⟩

theorem soliton_failure (h : F.KappaSolution J κ) (hf : ¬ Classification F J)
    (hs : ∀ s ≤ 0, NoCompactSplit (F.S.metric s)) : SolitonFailure.{u} n := by
  let T (i : ℕ) := (i:ℝ) + 1
  have ht : ∀ i, 0 < T i := by intro i; unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  rcases flat_or_marked_blowdown h (Classical.arbitrary M) ht hu with he | ⟨hn,htan,c,f,V,hc⟩
  · exact (hf (Or.inl he)).elim
  let : CompactSpace (space c).M := hc.compact.mpr inferInstance
  let : ConnectedSpace (space c).M := hc.shrinker.connected
  by_cases hp : ParallelCurvature (space c).metric
  · have he := hc.einstein_past_of_constant h hs hu (hc.potential_of_parallel hp)
    by_contra hno
    apply hf
    apply h.classification_iff_parallel_past.mpr
    intro t ht₀
    have hb : t-1 < 0 := by linarith
    obtain ⟨l,hl⟩ := he (t-1) hb
    have hpos := hl.positive (h.compact_ricci_positive _ hb.le)
    obtain ⟨u,hu,hu'⟩ := constant_soliton hl
    refine ⟨t-1,by linarith,?_⟩
    by_contra hneg
    exact hno (soliton_failure_of_slice h hb (mul_pos (by norm_num) hpos) hu hu' hneg)
  obtain ⟨G,he,hG⟩ := marked_interior c
  apply soliton_failure_of_slice hG (t := -(1/2)) (by norm_num) zero_lt_one (f := f)
  · rw [he]
    exact hc.shrinker.soliton
  · rw [he]
    exact hc.normalized
  rwa [he]

end Backward
end AncientKRF
end
