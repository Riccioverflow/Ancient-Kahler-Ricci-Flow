import KRFRank.OneReturn

/-! # An isolated relative minimum is unique in its fixed component -/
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

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}

theorem ReturnSign.unique_minimum (hs : ReturnSign G x t σ) (h : StrictShrinker G J f)
    (hn : σ ≠ 0) (hx : gradFun G f x = 0)
    (hy : y ∈ fixedComponent (action h.kahler f t) x) (he : σ*f y ≤ σ*f x) (hz : Module.finrank ℝ (weightSpace G x 0) = 0) :
    y = x := by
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
  let B := {z : C | σ * f z.val ≤ σ * f x}
  have hb : IsPreconnected B := (h.no_pass_fixed hn x t).sublevel
    ((signed σ f).contMDiff.continuous.comp continuous_subtype_val) _
  have hi : IsPreconnected (Subtype.val '' B) :=
    hb.image _ continuous_subtype_val.continuousOn
  have hmem : x ∈ Subtype.val '' B := ⟨⟨x,fixed_mem h₀⟩,show σ*f x ≤ σ*f x by exact le_rfl,rfl⟩
  have his : isolated G f x :=
    ⟨hx,(isolated_iff_kernel hc h.kahler h.soliton hx).mpr (weight_zero_of_rank hz)⟩
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp his.2
  have hsub : Subtype.val '' B ⊆ U ∪ ({x} : Set M)ᶜ := by
    intro z _
    by_cases h : z = x
    · exact .inl (h.symm ▸ hu)
    exact .inr h
  by_contra hne
  obtain ⟨_,⟨z,hz',rfl⟩,hu',hne'⟩ := hi U _ ho isClosed_singleton.isOpen_compl hsub
    ⟨x,hmem,hu⟩ ⟨y,⟨⟨y,hy⟩,he,rfl⟩,hne⟩
  apply hne'
  apply hU hu'
  by_contra hreg
  exact (h.regular_fixed (p := x) (t := t) (y := z) hn hreg).not_min
    (Eventually.of_forall fun w => le_trans hz' (hs.bound h hn hx w.property))


end Soliton
end AncientKRF
end
