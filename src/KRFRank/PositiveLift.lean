import KRFRank.CompactDirection
import KRFRank.Cover
import DifferentialGeometry.Topology.Covering.SmoothLift
import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph

/-! # Lifting a positive immersion from a simply connected source -/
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

variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [SecondCountableTopology M]

variable {d r k : ℕ} {a c : ℝ} {C : RicciFactor.{u} d c} {A : RicciFactor.{u} r a}

theorem Product.Models.compact_of_positive_lift [CompactSpace C.N]
    (hm : Product.Models A k F.lifted (coverJ J)) (he : d = r)
    {t : ℝ} (ht : t ≤ 0) {f : C.N → M} (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f)
    (hp : ∀ x, ∀ v : TangentSpace (𝓡 d) x, v ≠ 0 →
      0 < ricciTensor (F.S.metric t) (f x)
        (mfderiv (𝓡 d) (𝓡 n) f x v) (mfderiv (𝓡 d) (𝓡 n) f x v)) :
    CompactSpace A.N := by
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hs : Function.Surjective (proj : UniversalCover M → M) :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
  let x₀ := Classical.arbitrary C.N
  obtain ⟨z,hz⟩ := hs (f x₀)
  obtain ⟨l,_,hl,h⟩ := DifferentialGeometry.Topology.exists_smooth_lift_of_simplyConnected
    (proj_isCoveringMap (X := M)) (proj_localDiffeo (I := 𝓡 n)) f hf x₀ z hz
  have hfl : proj ∘ ⇑l = f := funext hl
  rw [← hfl] at hp
  apply hm.compact_of_full (by rw [finrank_euclideanSpace_fin,he]) ht h
  intro x v hv
  have hp' := hp x v hv
  rw [mfderiv_comp_apply x ((proj_contMDiff (I := 𝓡 n)).mdifferentiableAt (by decide))
    (h.mdifferentiableAt (by decide)), (proj_hasMFDerivAt_id (I := 𝓡 n) (l x)).mfderiv] at hp'
  let g := F.S.metric t
  let w := mfderiv (𝓡 d) (𝓡 n) l x v
  have hr := ricciTensor_lifted_natural g (l x) w w
    (Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric g) (l x))
    (Connection.chartRiemannBasisIdentity_LeviCivita g (proj (l x)))
  exact lt_of_lt_of_eq hp' hr.symm

end AncientKRF
end
