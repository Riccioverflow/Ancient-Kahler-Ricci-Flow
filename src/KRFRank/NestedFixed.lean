import KRFRank.MorseSix
import KRFRank.FixedTime

/-! # Nested fixed components agree if they have the same tangent space at one point -/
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

variable {B : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

omit [ConnectedSpace M] in
theorem return_mono (ha : Preserves G A) (hx : x ∈ fixedComponent A p)
    (he : fixedComponent A p ⊆ fixedComponent B p) :
    returnSpace A x ≤ returnSpace B x := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  intro v hv
  obtain ⟨γ,hγ,_,h₀,hd,hh⟩ := fixed_geodesic hc A ha (fixed_apply hx) v (mem_returnSpace.mp hv)
  have hi (s) := fixed_apply (he (fixed_path hx hγ.continuous h₀ hh s))
  have ht := fixed_velocity (A := B) hγ hi 0
  let F := fun (y : M) (w : Eu) => (mfderiv I₁ I₁ B y w : Eu)
  exact mem_returnSpace.mpr ((congrArg₂ F h₀ hd).symm.trans (ht.trans hd))

theorem StrictShrinker.nested_fixed (h : StrictShrinker G J f)
    (hp : gradFun G f p = 0)
    (he : fixedComponent (action h.kahler f t) p ⊆ fixedComponent (action h.kahler f θ) p)
    (hu : returnSpace (action h.kahler f θ) p ≤ returnSpace (action h.kahler f t) p) :
    fixedComponent (action h.kahler f θ) p ⊆ fixedComponent (action h.kahler f t) p := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let A := action h.kahler f t
  let B := action h.kahler f θ
  let C := fixedComponent B p
  have ha : Preserves G A := action_isometry h.kahler h.soliton _
  have hb : Preserves G B := action_isometry h.kahler h.soliton _
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have hA : A p = p := action_fixed h.kahler hp _
  have hB : B p = p := action_fixed h.kahler hp _
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp
    ⟨⟨p,fixed_mem hB⟩,isPreconnected_connectedComponentIn⟩
  let D := {z : C | z.val ∈ fixedComponent A p}
  have hd : IsClosed D := (fixed_compact A.continuous hA).isClosed.preimage continuous_subtype_val
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hz' : z.val ∈ fixedComponent A p := hz
    have hv : returnSpace A z.val = returnSpace B z.val := by
      refine Submodule.eq_of_le_of_finrank_le (return_mono ha hz' he) ?_
      have hh := fixed_flip hB z.property
      exact (return_rank h.kahler h.soliton (fixed_apply z.property) hh).trans
        ((Submodule.finrank_mono hu).trans (return_rank h.kahler h.soliton hA hz'))
    obtain ⟨e,he',hi⟩ := radial_injective hc z.val
    filter_upwards [he'.lift_images (y := z) hb hi _ univ_mem] with y hy
    obtain ⟨v,_,rfl⟩ := hy
    have ht : (v.val : Tw z.val) ∈ returnSpace A z.val := by
      rw [hv]
      exact v.property
    exact (he'.liftFixed (y := (⟨z.val,hz'⟩ : fixedComponent A p)) ha ⟨v.val,ht⟩).property
  have hh := IsClopen.eq_univ ⟨hd,ho⟩ ⟨⟨p,fixed_mem hB⟩,fixed_mem hA⟩
  exact fun x hx => show (⟨x,hx⟩ : C) ∈ D from hh.symm ▸ mem_univ _


end Soliton
end AncientKRF
end
