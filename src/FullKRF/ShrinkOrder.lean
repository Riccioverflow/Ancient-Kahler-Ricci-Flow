import FullKRF.ShrinkPacking

/-! # Finiteness and the volume term in the order bound -/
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
open Factor DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

omit [IsManifold (𝓡 n) ∞ M] [SigmaCompactSpace M] in
theorem singleton_of_dim_zero (hn : n = 0) : Subsingleton M := by
  subst n
  constructor
  intro x y
  let e := chartAt (EuclideanSpace ℝ (Fin 0)) y
  have hy : y ∈ e.source := mem_chart_source _ _
  have he : e.source = {y} := by
    ext z
    exact ⟨fun hz => e.injOn hz hy (Subsingleton.elim _ _),
      fun hz => (show z = y from hz).symm ▸ hy⟩
  have ho : IsOpen ({y} : Set M) := he ▸ e.open_source
  have hc : IsClopen ({y} : Set M) := ⟨isClosed_singleton,ho⟩
  exact (show x ∈ ({y} : Set M) by rw [hc.eq_univ (singleton_nonempty y)]; exact mem_univ _)

theorem RicciShrinker.finite_pi_one (h : RicciShrinker G f)
    (nc : SliceNoncollapsed G κ) (p : M) : Finite (FundamentalGroup M p) := by
  by_cases hn : n = 0
  · let : Subsingleton M := singleton_of_dim_zero hn
    let : SimplyConnectedSpace M := inferInstance
    infer_instance
  let : NeZero n := ⟨hn⟩
  exact h.finite_pi_one_posdim nc p

/-- This condition concerns only one ball around a minimum and does not
involve a lower volume bound or a topological hypothesis on the manifold. -/
def ShrinkVolumeBound (n : ℕ) (V : ℝ) : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
    {g : SmoothRiemannianMetric (𝓡 n) X} {u : C^∞⟮𝓡 n,X;ℝ⟯},
    RicciShrinker g u → ∀ x, IsMinOn (⇑u) univ x →
      (vol g x (orbitRadius n + testRadius n)).toReal ≤ V

theorem RicciShrinker.order_of_volume (h : RicciShrinker G f)
    (nc : SliceNoncollapsed G κ) (p : M) {V : ℝ} (hv : ShrinkVolumeBound.{u} n V) :
    (Nat.card (FundamentalGroup M p) : ℝ) ≤ max 1 (V / (κ * testRadius n ^ n)) := by
  by_cases hn : n = 0
  · let : Subsingleton M := singleton_of_dim_zero hn
    let : SimplyConnectedSpace M := inferInstance
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩,Nat.cast_one]
    exact le_max_left _ _
  let : NeZero n := ⟨hn⟩
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : Finite (FundamentalGroup M p) := h.finite_pi_one nc p
  let : Fintype (FundamentalGroup M p) := Fintype.ofFinite _
  obtain ⟨x,hx,hc⟩ := h.packing_at_min nc
  have he := hc (Finset.univ : Finset (FundamentalGroup M p))
  rw [Finset.card_univ,← Nat.card_eq_fintype_card] at he
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ (mul_pos nc.1 (pow_pos (testRadius_pos n) n))).mpr
  exact he.trans (hv h.lift x hx)

end Paper
end AncientKRF
end
