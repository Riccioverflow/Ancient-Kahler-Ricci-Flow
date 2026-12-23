import KRFRank.Obstruction
import KRFIdentify.Result
import KRFSphere.Piece

/-! # Excluding exact approximations on a single factor without separate noncollapsing -/
noncomputable section
open Bundle Manifold Set Filter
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
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

namespace MarkedLimit

open Sphere Backward
open DifferentialGeometry.Topology.Morse
set_option backward.isDefEq.respectTransparency false
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact
variable (c : MarkedLimit F o ht) {B : TangentJ (𝓡 n) c.P.M} {D : ℝ}

theorem excludes_compact_immersion (hk : IsKahler c.P.metric B)
    (hc : Parallel.SmoothCharts (c.pulledJ J) B) (hd : 0 < D)
    (hf : ∀ i, ∃ q, ExactForm q J ∧ DistortionBound (F.S.metric (-(T i))) q D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℝ,E) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [CompactSpace Y] [Nonempty Y]
    {g : SmoothRiemannianMetric 𝓘(ℝ,E) Y} {U : TangentJ 𝓘(ℝ,E) Y}
    (hy : IsKahler g U) {j : Y → c.P.M}
    (hj : HolomorphicImmersion g U c.P.metric B j) : False := by
  let ε := 1 / (4 * D)
  have hε : 0 < ε := by unfold ε; positivity
  have he : D * ε < 1/2 := by
    have hh : D * ε = 1/4 := by unfold ε; field_simp
    rw [hh]
    norm_num
  obtain ⟨G,hG,hm⟩ := c.models
  have hK := isCompact_range hj.smooth.continuous
  obtain ⟨i,⟨W,_,hW,hw⟩,hs,hpos,herr⟩ := ((hm _ hK).and
    ((c.source hK).and ((hc.tames hG hk hK).and (hc.defect hG hK hε)))).exists
  obtain ⟨q,⟨α,hα⟩,hq⟩ := hf (c.σ i)
  have hs' x := (c.D i).contMDiffOn.contMDiffAt
    ((c.D i).open_source.mem_nhds (hs (mem_range_self (f := j) x)))
  let f := (c.D i) ∘ j
  have hfs : ContMDiff 𝓘(ℝ,E) (𝓡 n) ∞ f := fun x => (hs' x).comp x (hj.smooth x)
  have heq x v : mfderiv 𝓘(ℝ,E) (𝓡 n) f x v =
      c.dmap i (j x) (mfderiv 𝓘(ℝ,E) (𝓡 n) j x v) :=
    mfderiv_comp_apply x ((hs' x).mdifferentiableAt (by decide))
      (hj.smooth.mdifferentiableAt (by decide)) v
  apply no_exact_pullback hy hfs α
  intro x v hv
  rw [hα,heq,heq,hj.complex]
  let z := mfderiv 𝓘(ℝ,E) (𝓡 n) j x v
  have hz : z ≠ 0 := (map_ne_zero_iff _ (hj.injective_derivative x)).mpr hv
  have ht' := hpos (j x) (mem_range_self x) z
  have hu := herr (j x) (mem_range_self x) z
  have hmm (v w) : (G i).inner (j x) v w =
      (c.slice i).inner (c.D i (j x)) (c.dmap i (j x) v) (c.dmap i (j x) w) :=
    hw _ (hW (mem_range_self x)) v w
  have hJ := c.intertwines (J := J) (hs (mem_range_self x))
  rw [hmm,hJ] at ht'
  rw [hmm,map_sub,hJ] at hu
  exact positive_pair (hq.dilate (ht (c.σ i))) he (c.P.metric.pos _ z hz) ht' hu

theorem excludes_shrinker {u : C^∞⟮𝓡 n, c.P.M; ℝ⟯}
    (h : Shrinker c.P B u) (hc : Parallel.SmoothCharts (c.pulledJ J) B) (hd : 0 < D)
    (hf : ∀ i, ∃ q, ExactForm q J ∧ DistortionBound (F.S.metric (-(T i))) q D) : False := by
  by_cases hm : CompactSpace c.P.M
  · let : Nonempty c.P.M := ⟨c.P.basepoint⟩
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by have := h.toCurved.two; omega⟩
    exact c.excludes_compact_immersion h.kahler hc hd hf h.kahler HolomorphicImmersion.refl
  obtain ⟨d,_,C,j,_,_,_,_,hj,_⟩ := h.compact_piece hm
  let : NeZero (Module.finrank ℝ (MorseModel d)) := ⟨by have := C.data.two; omega⟩
  exact c.excludes_compact_immersion h.kahler hc hd hf C.data.kahler hj

end MarkedLimit
end AncientKRF.Factor
end
