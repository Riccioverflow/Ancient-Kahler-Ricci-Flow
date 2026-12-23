import FullKRF.CoverScale

/-! # One order bound for both shrinkers and Type-I κ-solutions -/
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
open Factor RealBackward
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

theorem RealKappa.order_le_of_nonflat (h : RealKappa F κ) (hi : F.IsTypeI)
    (hn : Nonflat F) (p : M) :
    (Nat.card (FundamentalGroup M p) : ℝ) ≤ groupBound n κ := by
  have hd := hn.two_le
  let : NeZero n := ⟨by omega⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  let T := fun i : ℕ => ((i+1 : ℕ) : ℝ)
  have ht (i : ℕ) : 0 < T i := by unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨c,hc,he,_,f,hf⟩ := fixed_shrinker h hi hn p ht hu
  let : ConnectedSpace (space c).M := hc.connected
  have nc := hc.nc (-1) (by norm_num)
  rw [he] at nc
  have hu := hf.order_le nc (space c).basepoint
  exact (Nat.cast_le.mpr (order_mono c p (fun _ => rfl) hd)).trans hu

def commonBound (n : ℕ) (κ : ℝ) : ℝ :=
  max (groupBound n κ) (unitVol n * 2 ^ n / κ)

theorem commonBound_pos (n : ℕ) (κ : ℝ) : 0 < commonBound n κ :=
  (groupBound_pos _ _).trans_le (le_max_left _ _)

theorem RicciShrinker.common_bound {f : C^∞⟮𝓡 n,M;ℝ⟯} (h : RicciShrinker G f)
    (nc : SliceNoncollapsed G κ) (p : M) :
    (Nat.card (FundamentalGroup M p) : ℝ) ≤ commonBound n κ :=
  (h.order_le nc p).trans (le_max_left _ _)

/-- The constant here is uniform even when the Type-I constant is not.
No hypothesis on the splitting of the universal cover is needed. -/
theorem RealKappa.typeI_order (h : RealKappa F κ) (hi : F.IsTypeI) (p : M) :
    Finite (FundamentalGroup M p) ∧
      (Nat.card (FundamentalGroup M p) : ℝ) ≤ commonBound n κ := by
  have hf := h.finite_pi_one hi p
  refine ⟨hf,?_⟩
  by_cases hn : Nonflat F
  · exact (h.order_le_of_nonflat hi hn p).trans (le_max_left _ _)
  by_cases h0 : n = 0
  · let : Subsingleton M := singleton_of_dim_zero h0
    let : SimplyConnectedSpace M := inferInstance
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,Nat.cast_one]
    exact (le_max_left _ _).trans (le_max_left _ _)
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : Fintype (FundamentalGroup M p) := Fintype.ofFinite _
  have hc : RealControl F := ⟨h.pic.nonneg,h.bounded⟩
  have he := RealDeck.flat_bound hc h.nc (by rw [finrank_euclideanSpace_fin]; omega)
    (fun x => Classical.byContradiction fun hx => hn ⟨0,le_rfl,x,hx⟩)
    (Finset.univ : Finset (FundamentalGroup M p))
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,finrank_euclideanSpace_fin] at he
  exact ((le_div_iff₀ (h.nc 0 le_rfl).1).mpr he).trans (le_max_right _ _)

end Paper
end AncientKRF
end
