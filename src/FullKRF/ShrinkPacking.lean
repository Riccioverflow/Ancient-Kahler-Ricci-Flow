import FullKRF.ShrinkBalls
import KRFCover.Compact
import DifferentialGeometry.Geometry.Comparison.Volume.InducedVolumeComparison

/-! # Packing on the universal cover of an arbitrary noncollapsed shrinker -/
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
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Comparison.Volume
variable [ConnectedSpace M] [NeZero n] {f : C^∞⟮𝓡 n,M;ℝ⟯}

section Covering
variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [Inhabited M] [SecondCountableTopology M]

omit [NeZero n] in
theorem RicciShrinker.lift (h : RicciShrinker G f) :
    RicciShrinker (liftedMetric G) (f.comp ⟨proj,proj_contMDiff (I := 𝓡 n)⟩) := by
  have H := normalizedGradientRicciSoliton_liftedMetric h.dg
  exact ⟨H.1,H.2.1,H.2.2⟩

theorem RicciShrinker.packing_at_min (h : RicciShrinker G f) (nc : SliceNoncollapsed G κ) :
    ∃ x : UniversalCover M,
      IsMinOn (fun z : UniversalCover M => f (proj z)) univ x ∧
      ∀ s : Finset (FundamentalGroup M (default : M)),
        (s.card : ℝ) * (κ * testRadius n ^ n) ≤
          (vol (liftedMetric G) x (orbitRadius n + testRadius n)).toReal := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hs : Function.Surjective (proj : UniversalCover M → M) :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
  have hl := h.lift
  obtain ⟨x,hx⟩ := normalizedGradientRicciSoliton_exists_potential_minimizer hl.dg
  have hx' : IsMinOn (⇑f) univ (proj x) := by
    intro y _
    obtain ⟨z,rfl⟩ := hs y
    exact hx (mem_univ z)
  refine ⟨x,hx,fun s => ?_⟩
  have hr := (testRadius_pos n).le
  have hp := Cover.packing G x s (orbitRadius_pos n).le hr
    (fun a _ => hl.minima_close hx (a • x) (by
      change f (proj (a • x)) = f (proj x)
      rw [proj_deckAct]))
  have hq := (mul_le_mul_right (h.lower_volume hx' nc) (s.card : ℝ≥0∞)).trans hp
  have ht : vol (liftedMetric G) x (orbitRadius n + testRadius n) < ⊤ :=
    ballVolume_lt_top_of_riemannianMetricComplete hl.complete _ _
  have hv := ENNReal.toReal_mono ht.ne hq
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal nc.1.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr] at hv
  exact hv

end Covering

theorem RicciShrinker.finite_pi_one_posdim (h : RicciShrinker G f)
    (nc : SliceNoncollapsed G κ) (p : M) : Finite (FundamentalGroup M p) := by
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨x,_,hc⟩ := h.packing_at_min nc
  let V := (vol (liftedMetric G) x (orbitRadius n + testRadius n)).toReal
  have hk := mul_pos nc.1 (pow_pos (testRadius_pos n) n)
  obtain ⟨k,hk'⟩ := exists_nat_gt (V / (κ * testRadius n ^ n))
  by_contra hbad
  let : Infinite (FundamentalGroup M p) := ⟨hbad⟩
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (FundamentalGroup M p) k
  have he := hc s
  rw [hs] at he
  exact ((div_lt_iff₀ hk).mp hk').not_ge he

end Paper
end AncientKRF
end
