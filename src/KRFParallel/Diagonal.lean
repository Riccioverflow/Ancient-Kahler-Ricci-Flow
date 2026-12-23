import KRFEternal.Limit

/-!
# Smooth metric extensions and the common complex pullbacks

At fixed time the smooth metric extensions can depend on time. The
differentials, their domains and the pulled endomorphisms do not.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

variable {B} (c : Seed B)

open DifferentialGeometry.Geometry.Metric.Convergence

theorem diagonal_models (t : ℝ) :
    Models (metric c t) (fun i => pull c (diag c i) t) := by
  obtain ⟨j,hj⟩ := covers t
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  let φ : ℕ → ℕ := fun i => f (i - j)
  have hφ : Tendsto φ atTop atTop := by
    apply hf.tendsto_atTop.comp
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (n+j)).mono fun i hi => by
      change n ≤ i - j
      omega
  refine ((row c j).models t hj).reindex hφ ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  have hd : diag c i = (row c j).σ (φ i) := by
    unfold φ
    rw [← he, Nat.sub_add_cancel hi]
  rw [hd]

/-- The formulas hold throughout an open neighbourhood of the given
compact set, simultaneously for every vector in every fiber there. -/
theorem local_pullbacks (t : ℝ) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) (space c).M,
      MetricCInfConvergenceOnCompacts G (metric c t) (metric c t) ∧
      ∀ K : Set (space c).M, IsCompact K → ∀ᶠ i in atTop,
        IsKahler ((B.term (index c i)).metric t) J ∧
        ∃ U : Set (space c).M, IsOpen U ∧ K ⊆ U ∧
          U ⊆ (maps c).source (diag c i) ∧
          IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (compare c i) U ∧
          (∀ x ∈ U, ∀ v w, (G i).inner x v w =
            ((B.term (index c i)).metric t).inner (compare c i x)
              (dmap c i x v) (dmap c i x w)) ∧
          (∀ x ∈ U, ∀ v, dmap c i x (pulledJ c i x v) =
            J (compare c i x) (dmap c i x v)) := by
  obtain ⟨G,hG,he⟩ := diagonal_models c t
  refine ⟨G,hG,?_⟩
  intro K hK
  obtain ⟨N,hN⟩ := (maps c).source_subset hK
  filter_upwards [he K hK,good_times c t,eventually_ge_atTop N] with i hi hk hN'
  obtain ⟨U,hU,hKU,hp⟩ := hi
  have hm := hN _ (hN'.trans ((diag_mono c).id_le i))
  let V := U ∩ (maps c).source (diag c i)
  have hd : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (compare c i) V := by
    rintro ⟨x,hx⟩
    let D : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ := (maps c).partialDiffeomorph (diag c i)
    exact PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      D hx.2
  refine ⟨hk.1,V,hU.inter ((maps c).source_open _),Set.subset_inter hKU hm,
    Set.inter_subset_right,hd,fun x hx => hp x hx.1,?_⟩
  intro x hx v
  have hb : Function.Bijective (dmap c i x) :=
    ((hd ⟨x,hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
  unfold pulledJ
  rw [dite_eq_left hb]
  exact (LinearEquiv.ofBijective (dmap c i x) hb).apply_symm_apply _

end Eternal
end AncientKRF
