import KRFRank.HamMoment

/-! # Eigenvectors, nullity and critical level estimates on a fixed component -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {L : List ℝ} {h : StrictShrinker G J f}

open Finset
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "Rk" => Module.finrank ℝ Eu
local notation "Tw" => TangentSpace I₁
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open Hamiltonian
variable {l : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
    [IsManifold (𝓡 l) ∞ N] [T2Space N] {b : SmoothRiemannianMetric (𝓡 l) N}
    {K : TangentJ (𝓡 l) N} {F : C^∞⟮𝓡 l,N;ℝ⟯} {i : N → M} {t : ℝ}

namespace FixedHamiltonian



section
omit [ConnectedSpace M] [SigmaCompactSpace M] [NeZero n]

theorem critical (D : FixedHamiltonian h t b K F i) (z : N) :
    gradFun b F z = 0 ↔ gradFun G f (i z) = 0 := by
  rw [← D.grad z,← map_zero (mfderiv (𝓡 l) I₁ i z)]
  exact (D.incl.inj z).eq_iff.symm

theorem square (D : FixedHamiltonian h t b K F i) (z : N) :
    gradSq b F z = gradSq G f (i z) := by
  change b.inner z (gradFun b F z) (gradFun b F z) = _
  rw [D.incl.metric,D.grad]
  rfl

theorem eigen (D : FixedHamiltonian h t b K F i) (z : N)
    (v : TangentSpace (𝓡 l) z) (a : ℝ) :
    Eigen b F z v a ↔ Weight G (i z) (mfderiv (𝓡 l) I₁ i z v) a := by
  change leviCivitaConnection b (gradG b F) z v = a • v ↔ _
  rw [← (D.incl.inj z).eq_iff,D.hess,shift_gradient h.soliton,map_smul,
    Weight,sub_smul]
  constructor
  · intro he
    rw [← he,sub_sub_cancel]
  intro he
  rw [he,sub_sub_cancel]

theorem nullity_le (D : FixedHamiltonian h t b K F i) (z : N) :
    Module.finrank ℝ (space b F z 0) ≤ Module.finrank ℝ (weightSpace G (i z) 0) := by
  let L := (mfderiv (𝓡 l) I₁ i z).toLinearMap
  have hl : ∀ v ∈ space b F z 0, L v ∈ weightSpace G (i z) 0 :=
    fun v hv => weight_mem.mpr ((D.eigen z v 0).mp (mem_space.mp hv))
  exact LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (L.restrict hl) from
      fun _ _ he => Subtype.ext (D.incl.inj z (congrArg Subtype.val he)))
end

omit [SigmaCompactSpace M] in
theorem controlled (D : FixedHamiltonian h t b K F i) (H : FastSlice h p q r) :
    Controlled b F := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  constructor
  · intro z v a hv ha
    have hn : mfderiv (𝓡 l) I₁ i z v ≠ 0 :=
      fun hz => hv (D.incl.inj z (hz.trans (map_zero _).symm))
    exact (H.bound _ _ a hn ((D.eigen z v a).mp ha)).trans_lt (H.small.trans (by norm_num))
  · refine (critical_values_finite hc h.kahler h.soliton).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨i z,(D.critical z).mp hz,(D.potential z).symm⟩
  intro z hz
  obtain ⟨C,hC,hu⟩ := critical_control h.kahler h.soliton ((D.critical z).mp hz)
  refine ⟨C,hC,?_⟩
  filter_upwards [(D.incl.regular z).continuousAt.eventually hu] with y hy
  rw [D.square,D.potential,D.potential]
  exact hy

end FixedHamiltonian

end Soliton

end AncientKRF
end
