import KRFSphere.StaticProduct
import KRFSphere.Projected
import KRFSphere.Piece

/-! # At least four positive Ricci directions on the limit over an exact target -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Sphere
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open Product DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply
attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact


open Whole Dolbeault DifferentialGeometry.Geometry.Metric.Convergence.Naturality

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) X} {B : TangentJ 𝓘(ℝ,E) X}
  {V : ℕ → TangentJ 𝓘(ℝ,E) M}

theorem Curved.positive_slice [ConnectedSpace M] (hs : Curved g J) (hn : ¬CompactSpace M)
    (hq : Exact q B) (hj : ∀ x v, B x (B x v) = -v)
    (hv : Parallel.SmoothCharts V J)
    {seq : ℕ → PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M X ∞} (hl : Compared V B seq) :
    ∃ d : ℕ, 4 ≤ d ∧ d + 2 ≤ Module.finrank ℝ E ∧
      ∃ (C : PositiveFactor.{u} d) (i : C.N → M),
        HolomorphicImmersion C.metric C.complex g J i ∧
        ∀ x v, ricciTensor g (i x) (mfderiv 𝓘(ℝ,MorseModel d) 𝓘(ℝ,E) i x v)
          (mfderiv 𝓘(ℝ,MorseModel d) 𝓘(ℝ,E) i x v) = ricciTensor C.metric x v v := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓘(ℝ,E))
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact 𝓘(ℝ,E)
  have hu : ¬CompactSpace (UniversalCover M) := by
    intro hc
    let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    have hp : Function.Surjective (proj : UniversalCover M → M) :=
      DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
    exact hn (hp.compactSpace (proj_contMDiff (I := 𝓘(ℝ,E))).continuous)
  obtain ⟨d,k,C,hk,hd,h₂,⟨r,hr⟩,e,he,hg⟩ := hs.lift.split_noncompact hu
  have h₄ : 4 ≤ d := by
    by_contra! hdim
    have hc : Module.finrank ℝ (MorseModel d) = 2 := by simp [MorseModel]; omega
    let : NeZero (Module.finrank ℝ (MorseModel d)) := ⟨by omega⟩
    obtain ⟨a⟩ := twoCharts C.data hc
    have hf (x : UniversalCover M) :
        IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ proj x := by
      apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
        (proj_contMDiff (I := 𝓘(ℝ,E))).contMDiffOn isOpen_univ (mem_univ x) rfl
      exact (projection_immersion g J).injective_derivative x
    exact hq.no_spherical_cover hj C.data.kahler a hv hl hf (coverJ_intertwines J) e he
  let j := fun x : C.N => (x,(0 : CSpace k))
  let I := 𝓘(ℝ,MorseModel d)
  let R := I.prod 𝓘(ℝ,CSpace k)
  have hj' : ContMDiff I R ∞ j := contMDiff_id.prodMk contMDiff_const
  have dl (x : C.N) (v : TangentSpace I x) :
      mfderiv I 𝓘(ℝ,E) (e ∘ j) x v = mfderiv R 𝓘(ℝ,E) e (j x) (v,0) := by
    rw [mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide))
      (hj'.mdifferentiableAt (by decide))]
    unfold j
    rw [mfderiv_prod_left]
    rfl
  have hi : HolomorphicImmersion C.metric C.complex (liftedMetric g) (coverJ J) (e ∘ j) := by
    refine ⟨e.contMDiff.comp hj',?_,?_⟩
    · intro x v w
      rw [dl,dl,Function.comp_apply,← pullbackMetricCross_inner,hg,
        SmoothRiemannianMetric.prod_inner]
      change C.metric.inner x v w + (euclideanMetric (E := CSpace k)).inner 0 0 0 = _
      rw [map_zero,add_zero]
    · intro x v
      rw [dl,dl]
      have h₁ := he (j x) (v,0)
      change mfderiv R 𝓘(ℝ,E) e (j x) (C.complex x v,Complex.I • (0 : CSpace k)) = _ at h₁
      rw [smul_zero] at h₁
      exact h₁
  have hp := projection_immersion g J
  refine ⟨d,h₄,by omega,C,proj ∘ (e ∘ j),hp.comp hi,?_⟩
  intro x v
  rw [mfderiv_comp_apply x (hp.smooth.mdifferentiableAt (by decide))
    (hi.smooth.mdifferentiableAt (by decide)),dl]
  let y := e (j x)
  let w := mfderiv R 𝓘(ℝ,E) e (j x) (v,0)
  have h₁ := ricciTensor_cross (liftedMetric g) e (j x) (v,0) (v,0)
  rw [hg,ricciTensor_productMetric,euclideanMetric_ricciTensor,add_zero] at h₁
  have h₂ := ricciTensor_lifted_natural g y w w
    (Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric g) y)
    (Connection.chartRiemannBasisIdentity_LeviCivita g (proj y))
  have hx : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) proj y w = w := by
    rw [(proj_hasMFDerivAt_id (I := 𝓘(ℝ,E)) y).mfderiv]
    rfl
  change ricciTensor g (proj y) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) proj y w)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) proj y w) = _
  rw [hx]
  exact (h₁.trans h₂).symm

theorem Curved.positive_directions [ConnectedSpace M] (hs : Curved g J) (hn : ¬CompactSpace M)
    (hq : Exact q B) (hj : ∀ x v, B x (B x v) = -v)
    (hv : Parallel.SmoothCharts V J)
    {seq : ℕ → PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M X ∞} (hl : Compared V B seq) :
    ∃ d : ℕ, 4 ≤ d ∧ d + 2 ≤ Module.finrank ℝ E ∧
      ∃ (x : M) (A : MorseModel d →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) x),
        ∀ v, v ≠ 0 → 0 < ricciTensor g x (A v) (A v) := by
  obtain ⟨d,h₄,hd,C,i,_,hr⟩ := hs.positive_slice hn hq hj hv hl
  let x := Classical.arbitrary C.N
  refine ⟨d,h₄,hd,i x,(mfderiv 𝓘(ℝ,MorseModel d) 𝓘(ℝ,E) i x).toLinearMap,?_⟩
  exact fun v hv => (C.positive x v hv).trans_eq (hr x v).symm

end AncientKRF.Sphere
end
