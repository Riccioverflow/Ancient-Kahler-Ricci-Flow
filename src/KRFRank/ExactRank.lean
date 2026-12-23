import KRFRank.SmallPSH
import KRFSphere.RestrictArea

/-! # An exact positive form and a single rank observation in any dimension -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

open Sphere Backward
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

theorem Product.RicciFactor.not_euclidean {d : ℕ} (C : RicciFactor.{u} d κ)
    (hd : d ≠ 0) (p : C.N) : ¬ComplexEuclidean C.flow C.complex p := by
  rintro ⟨k,hk,e,_,_,he⟩
  rw [finrank_euclideanSpace_fin] at hk
  let : NeZero k := ⟨by omega⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : CSpace k)
  let L := e.mfderivToContinuousLinearEquiv (by decide) 0
  have h₁ : L v ≠ 0 := (map_ne_zero_iff _ L.injective).mpr hv
  have h₂ := ricciTensor_cross (C.flow.S.metric 0) e 0 v v
  rw [he 0 le_rfl,euclideanMetric_ricciTensor] at h₂
  exact (C.positive 0 le_rfl _ _ h₁).ne h₂

theorem AncientFlow.KappaSolution.euclidean_of_exact_rank (hs : F.KappaSolution J κ)
    {q : SmoothRiemannianMetric (𝓡 n) M} (hq : ExactForm q J)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 6) :
    ∀ x, ComplexEuclidean F J x := by
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,k,c,C,_,_,_,hR,hm⟩ := hs.cover_model
  by_cases hd : d = 0
  · exact hs.flat_model fun s hs y => scalar_zero_of_rank_zero y ((hR s hs y).trans hd)
  rw [hR t ht p] at hr
  obtain ⟨e,hi⟩ := hm.leaves
  have hf := (projection_immersion (F.S.metric 0) J).comp (hi 0)
  have he : Dolbeault.Exact q J := hq
  obtain ⟨Q,hQ⟩ := he.restrict hf
  let x := Classical.arbitrary C.N
  exact (C.not_euclidean hd x (euclidean_of_small_exact C.solution (q := Q) hQ hr x)).elim

theorem AncientFlow.KappaSolution.theorem_3_3_of_psh_rank (hs : F.KappaSolution J κ)
    {ρ : M → ℝ} (hρ : StrictPSH (F.S.metric 0) J ρ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 6) :
    Classification F J := by
  obtain ⟨q,hq⟩ := Dolbeault.of_strict (hs.kahler 0 le_rfl) hρ
  exact Or.inl (hs.euclidean_of_exact_rank (q := q) hq ht hr)

end AncientKRF
end
