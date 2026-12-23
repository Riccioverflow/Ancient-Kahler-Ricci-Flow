import KRFRank.ExtremeNullity

/-! # Keeping the reduced volume bound on a minimal strict shrinker -/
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


theorem mass_obstruction (h : F.KappaSolution J κ) (hf : ¬ Classification F J)
    (hmin : ∀ i < n, ¬ CompactFailure.{u} i)
    (hs : ∀ s ≤ 0, NoCompactSplit (F.S.metric s)) :
    ∃ B : RicciFactor.{u} n κ, CompactSpace B.N ∧
      ∃ (g : SmoothRiemannianMetric (𝓡 n) B.N) (f : C^∞⟮𝓡 n,B.N;ℝ⟯),
        Soliton.StrictShrinker g B.complex f ∧ normalizedShrinkerMass g f ≤ 1 ∧
        ∃ x y, f x ≠ f y := by
  let T (i : ℕ) := (i:ℝ) + 1
  have ht : ∀ i, 0 < T i := by intro i; unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  rcases flat_or_marked_blowdown h (Classical.arbitrary M) ht hu with he | ⟨hn,htan,c,f,V,hc⟩
  · exact (hf (Or.inl he)).elim
  let : CompactSpace (space c).M := hc.compact.mpr inferInstance
  let : ConnectedSpace (space c).M := hc.shrinker.connected
  have hne : ∃ x y, f x ≠ f y := by
    by_contra! he
    have hp := hc.einstein_past_of_constant h hs hu he
    apply hf
    apply h.classification_iff_scalar_past.mpr
    intro t ht₀
    obtain ⟨a,ha⟩ := hp (t-1) (by linarith)
    exact ⟨t-1,by linarith,fun x y => (ha.scalar_value x).trans (ha.scalar_value y).symm⟩
  obtain ⟨G,he,hG⟩ := marked_interior c
  let : SimplyConnectedSpace (space c).M := hG.simply_of_compact
  have hnp : ¬ ParallelCurvature (G.S.metric (-(1/2))) := by
    rw [he]
    intro hp
    obtain ⟨x,y,hxy⟩ := hne
    exact hxy (hc.potential_of_parallel hp x y)
  have ht' : -(1/2:ℝ) < 0 := by norm_num
  have hfail : ¬ Classification G (complex c) := fun e => hnp (e.parallel ht'.le)
  have hp := ((hG.no_compact_split hfail hmin _ ht'.le).parallel_or_positive hG ht').resolve_left hnp
  rw [he] at hp
  let B : RicciFactor.{u} n κ :=
    { N := (space c).M, flow := G, complex := complex c, solution := hG, positive := hG.compact_ricci_positive }
  refine ⟨B,(inferInstance : CompactSpace (space c).M),(space c).metric,f,
    ⟨hc.shrinker.kahler,hp,hc.shrinker.soliton,hc.normalized⟩,?_,hne⟩
  rw [hc.mass]
  exact (asymptoticReducedVolume_le_redVolume F.S 0 _ one_pos).trans
    (volume_le_one h le_rfl _ one_pos)

end Backward
end AncientKRF
end
