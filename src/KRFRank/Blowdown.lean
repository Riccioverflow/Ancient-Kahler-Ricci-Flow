import KRFRank.Marked
import KRFRank.Shift

/-! # Geometry and compactness of the marked shrinking limit -/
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


theorem flat_or_marked_blowdown (h : F.KappaSolution J κ) (p : M)
    {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    (∀ q, ComplexEuclidean F J q) ∨
    ∃ (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M)),
    ∃ c : Seed (train h ht hu (fun _ => p)),
    ∃ (u : C^∞⟮𝓡 n, (space c).M; ℝ⟯) (V : ℕ → TangentJ (𝓡 n) (space c).M),
      Blowdown F J κ p ht (space c) (complex c) u V := by
  rcases flat_or_kahler_shrinker h p ht hu with hflat |
    ⟨hn,htan,c,hc,hdim,he,⟨_,_,hpos⟩,ψ,f,_,hJ,hw,_,_,_,_,_,⟨hf,hsol,hham⟩,hσ,hfconv,hmass,_,_,hpr,_⟩
  · exact Or.inl hflat
  let L := train h ht hu (fun _ => p)
  have ht1 : (-1 : ℝ) < 0 := by norm_num
  have hm := hc.complete (-1) ht1
  have hk := hc.kahler (-1) ht1
  have hb := hc.bk (-1) ht1
  have hcap := hc.cap (-1) ht1
  have hs := (hpos (-1) ht1).2 (space c).basepoint
  change 0 < metricScalarAt ((limit c).metric (-1)) (space c).basepoint at hs
  rw [he] at hm hk hb hcap hs
  let D (i : ℕ) : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    (maps c).partialDiffeomorph (diag c (ψ i))
  obtain ⟨G,hG,hlocal⟩ := local_pullbacks c 0 zero_lt_one
  have hzero : metric c 0 = (space c).metric := by
    change metric c (-1+1) = _ at he
    rwa [neg_add_cancel] at he
  rw [hzero] at hG
  have hcomp : CompactSpace (space c).M ↔ CompactSpace M := by
    constructor
    · intro hp
      let : Nonempty (space c).M := ⟨(space c).basepoint⟩
      obtain ⟨i,_,_,_,hu',hd,_⟩ :=
        (hw.1.tendsto_atTop.eventually (hlocal univ isCompact_univ)).exists
      obtain ⟨e,_⟩ := onto_compact (D i) (hu'.trans hd)
      exact e.surjective.compactSpace e.contMDiff.continuous
    · intro hm'
      obtain ⟨A,hA⟩ := compact_upper h h.typeI (by simpa using hdim) p
      have all : {x | f x ≤ A} = univ := by
        apply eq_univ_of_forall
        intro x
        apply le_of_tendsto ((hfconv {x} isCompact_singleton).tendsto_at (mem_singleton x))
        filter_upwards [(hu.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop 1)] with i hi
        exact hA _ hi _
      exact isCompact_univ_iff.mp (all ▸ hpr A)
  obtain ⟨A,_,ha,hκ⟩ := marked_ancient c
  refine Or.inr ⟨hn,htan,c,⟨f,hf⟩,pulledJ c ∘ ψ,
    ⟨⟨hc.connected,hm,hk,hb,hsol,hpr,⟨L.C,L.cp,?_⟩,
      ⟨_,hs,fun hz => hs.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hz)⟩⟩,
      ⟨A,ha,hκ⟩,hJ,hcomp,hham,hmass,index c ∘ ψ,G ∘ ψ,D,hσ,hG.comp_subseq hw.1,
      fun i => centered c (ψ i),?_⟩⟩
  · intro x
    simpa only [neg_neg,div_one] using hcap x
  intro K hK
  refine ⟨hfconv K hK,?_⟩
  filter_upwards [hw.1.tendsto_atTop.eventually (hlocal K hK)] with i hi
  obtain ⟨_,_,_,hs',hd,_,hg,hj⟩ := hi
  exact ⟨hs'.trans hd,fun x hx => ⟨hj x (hs' hx),hg x (hs' hx)⟩⟩

theorem flat_or_blowdown (h : F.KappaSolution J κ) (p : M)
    {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    (∀ q, ComplexEuclidean F J q) ∨
      ∃ (P : PointedRiemannianManifold.{u} (𝓡 n)) (B : TangentJ (𝓡 n) P.M)
        (u : C^∞⟮𝓡 n, P.M; ℝ⟯) (V : ℕ → TangentJ (𝓡 n) P.M),
        Blowdown F J κ p ht P B u V := by
  rcases flat_or_marked_blowdown h p ht hu with hf | ⟨_,_,c,u,V,hc⟩
  · exact Or.inl hf
  exact Or.inr ⟨space c,complex c,u,V,hc⟩

end Backward
end AncientKRF
end
