import KRFRank.LevelTrace
import KRFRank.SlowerWeight
import KRFRank.CriticalValues

/-! # Choosing representatives of maximal nullity at the critical levels -/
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


def complexNullity (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) : ℕ :=
  Module.finrank ℝ (weightSpace G x 0) / 2

structure CriticalSelection (G : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n,M;ℝ⟯) (S : Finset M) : Prop where
  critical : ∀ i ∈ S, gradFun G f i = 0
  inj : Set.InjOn f ↑S
  covers : ∀ x, gradFun G f x = 0 → ∃ i ∈ S, f i = f x ∧
    ∀ y ∈ criticalLevel G f (f x), complexNullity G y ≤ complexNullity G i

omit [ConnectedSpace M] [NeZero n] [CompactSpace M] [SigmaCompactSpace M] in
theorem nullity_double (hk : IsKahler G J) (x : M) :
    Module.finrank ℝ (weightSpace G x 0) = 2 * complexNullity G x := by
  obtain ⟨k,hk⟩ := even_weightSpace hk x 0
  unfold complexNullity
  omega

theorem StrictShrinker.selection (h : StrictShrinker G J f) :
    ∃ S : Finset M, CriticalSelection G f S := by
  classical
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  let T := (f : M → ℝ) '' {x | gradFun G f x = 0}
  have ht : T.Finite := critical_values_finite hc h.kahler h.soliton
  let := ht.fintype
  have pick (a : T) : ∃ x ∈ criticalLevel G f a,
      ∀ y ∈ criticalLevel G f a, complexNullity G y ≤ complexNullity G x := by
    obtain ⟨x,hx,he⟩ := a.property
    let V := complexNullity G '' criticalLevel G f a
    have hv : V.Finite := by
      apply (Set.finite_Iic n).subset
      rintro _ ⟨y,_,rfl⟩
      have hle := (weightSpace G y 0).finrank_le
      have hd : Module.finrank ℝ (Tw y) = n := finrank_euclideanSpace_fin
      change complexNullity G y ≤ n
      unfold complexNullity
      omega
    obtain ⟨k,hk,hm⟩ := hv.toFinset.exists_max_image id
      ⟨_,hv.mem_toFinset.mpr ⟨x,⟨hx,he⟩,rfl⟩⟩
    obtain ⟨z,hz,rfl⟩ := hv.mem_toFinset.mp hk
    exact ⟨z,hz,fun y hy => hm _ (hv.mem_toFinset.mpr ⟨y,hy,rfl⟩)⟩
  choose u hu hm using pick
  refine ⟨univ.image u,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact (hu a).1
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact congrArg u (Subtype.ext ((hu a).2.symm.trans (he.trans (hu b).2)))
  intro x hx
  let a : T := ⟨f x,x,hx,rfl⟩
  exact ⟨u a,mem_image_of_mem u (mem_univ _),(hu a).2,hm a⟩

end Soliton

end AncientKRF
end
