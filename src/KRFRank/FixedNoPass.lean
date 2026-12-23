import KRFRank.FixedTests

/-! # A semidefinite restriction gives an extremum on the entire fixed component -/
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
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]



variable [ConnectedSpace M]

theorem StrictShrinker.no_pass_fixed (h : StrictShrinker G J f) (hn : σ ≠ 0)
    (p : M) (t : ℝ) :
    NoPass (fun z : fixedComponent (action h.kahler f t) p => σ * f z.val) := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  intro y
  by_cases hy : gradFun G f y.val = 0
  · by_cases hw : ReturnSign G y.val t σ
    · exact Or.inl (hw.fixed_local_min (h := h) hn hy)
    unfold ReturnSign at hw
    push Not at hw
    obtain ⟨v,a,hv,hw,ht,ha⟩ := hw
    obtain ⟨b,_,hu⟩ := unit_scale hv G
    have hw' : Weight G y.val (b • v) a := by rw [Weight,map_smul,hw,smul_comm]
    have hc : RiemannianMetricComplete G := by constructor; infer_instance
    obtain ⟨e,he,hi⟩ := radial_injective hc y.val
    exact Or.inr (he.fixed_downhill hi h.soliton hy hw' hu ha ht)
  exact Or.inr (h.regular_fixed hn hy)

theorem ReturnSign.bound (hw : ReturnSign G x t σ) (h : StrictShrinker G J f)
    (hn : σ ≠ 0) (hx : gradFun G f x = 0) (hy : q ∈ fixedComponent (action h.kahler f t) x) :
    σ * f x ≤ σ * f q := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let A := action h.kahler f t
  let C := fixedComponent A x
  have ha : Preserves G A := action_isometry h.kahler h.soliton _
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have h₀ : A x = x := action_fixed h.kahler hx _
  let : LocallyPathConnectedSpace C := locally_path_fixed hc ha x
  let : CompactSpace C := isCompact_iff_compactSpace.mp (fixed_compact A.continuous h₀)
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp
    ⟨⟨x,fixed_mem h₀⟩,isPreconnected_connectedComponentIn⟩
  let y : C := ⟨x,fixed_mem h₀⟩
  have hm := hw.fixed_local_min (h := h) (y := y) hn hx
  exact (h.no_pass_fixed hn x t).global_min
    ((signed σ f).contMDiff.continuous.comp continuous_subtype_val) hm ⟨q,hy⟩



end Soliton
end AncientKRF
end
