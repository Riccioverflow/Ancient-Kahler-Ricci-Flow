import KRFRank.ReflectionSmooth
import KRFSurface.Symmetry
import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse
import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
import DifferentialGeometry.Geometry.Exponential.IsometryEquivariance
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Smooth dependence on both arguments for the symmetries of a compact model -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "I₀" => ModelWithCorners.prod I₁ I₁
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem reflection_family [NeZero n] (h : CompactHermitianSymmetric F J) :
    ∃ S : M → M → M, ContMDiff I₀ I₁ ∞ (uncurry S) ∧
      (∀ x, S x x = x) ∧ (∀ x, Involutive (S x)) ∧
      (∀ x (v : TangentSpace I₁ x), mfderiv I₁ I₁ (S x) x v = -v) ∧
      ∀ p x v, mfderiv I₁ I₁ (S p) x (J x v) = J (S p x) (mfderiv I₁ I₁ (S p) x v) := by
  obtain ⟨hc,hn,_,hs⟩ := h
  choose A ha hi hd hj hg using hs
  let S := fun q x => A q x
  refine ⟨S,?_,ha,hi,hd,hj⟩
  let g := F.S.metric 0
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace En M
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle En (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let m : MetricSpace M := HopfRinow.riemMetricSpace (I := I₁) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold I₁ M := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace M m.toUniformSpace := by infer_instance
  have hE : IsMetricNorm (I := I₁) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  let P : TangentBundle I₁ M → M := fun b => expMapIntrinsic g hE b.proj b.2
  have hr : Reflections P S := by
    refine ⟨Bundle.ContMDiffRiemannianMetric.contMDiff_expMapIntrinsic_tangentBundle g hE,
      ?_,ha,hd,?_⟩
    · intro p
      obtain ⟨U,ho,hp,hl,he⟩ :=
        DiagonalExponential.exists_diagonalInverse_smooth_domain g hE p
      let L := DiagonalExponential.diagExpInv g hE p
      refine ⟨U,L,ho,hp,hl,fun z hz => ?_⟩
      obtain ⟨_,h₁,h₂⟩ := he z hz
      exact ⟨h₁,(congrArg (fun a => expMapIntrinsic g hE a ((L z).2 : En)) h₁).trans h₂⟩
    intro a x v
    have he (y : M) (v w : TangentSpace I₁ y) :
        g.inner (A a y) (mfderiv I₁ I₁ (A a) y v) (mfderiv I₁ I₁ (A a) y w) = g.inner y v w := by
      rw [← pullbackMetricCross_inner,show pullbackMetricCross g (A a) = g from hg a 0 le_rfl]
    exact expMapIntrinsic_isometry g hE (A a) he x v
  exact hr.joint


end AncientKRF.Sphere.Dolbeault
end
