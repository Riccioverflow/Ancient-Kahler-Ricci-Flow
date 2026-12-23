import KRFRank.NoDeficit

/-! # A connected fixed component contains all nearby fixed points -/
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



omit [SigmaCompactSpace M] in
theorem StrictShrinker.near_component (h : StrictShrinker G J f) {x y : M} {s : ℝ}
    (hy : y ∈ fixedComponent (action h.kahler f s) x) :
    ∀ᶠ z in 𝓝 y, gradFun G f z = 0 → z ∈ fixedComponent (action h.kahler f s) x := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  let A := action h.kahler f s
  let z : fixedComponent A x := ⟨y,hy⟩
  have ha : Preserves G A := action_isometry h.kahler h.soliton s
  obtain ⟨e,he,U,hU,hu⟩ := radial_injective hc y
  let D : Eu →ₗ[ℝ] Eu := (mfderiv I₁ I₁ A y).toLinearMap
  have h₁ : D ⁻¹' U ∈ 𝓝 (0:Eu) :=
    D.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  filter_upwards [he.images _ (inter_mem hU h₁)] with w hw
  obtain ⟨v,⟨hv,hd⟩,rfl⟩ := hw
  intro hh
  have hdv : D v = v := by
    apply hu hd hv
    change e (mfderiv I₁ I₁ A y v) = e v
    rw [← he.equivariant A ha (fixed_apply hy)]
    exact action_fixed h.kahler hh s
  exact (he.liftFixed (y := z) ha ⟨v,hdv⟩).property

omit [SigmaCompactSpace M] in
theorem StrictShrinker.near_value (h : StrictShrinker G J f) {x : M} (hx : gradFun G f x = 0) :
    ∀ᶠ z in 𝓝 x, gradFun G f z = 0 → f z = f x := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  exact critical_neighborhood hc h.kahler h.soliton hx

end Soliton

end AncientKRF
end
