import KRFRank.SpinRise

/-! # A step preserving both the component and the chosen phase constraint -/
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
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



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


variable [NeZero n]

theorem improving.step (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hi : improving G f σ x v)
    (ha : ∀ x v w, G.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = G.inner x v w)
    (hA : (mfderiv I₁ I₁ A x v : Eu) = (v : Eu))
    (hu : (⟨x,u⟩ : TM) ∈ spinSet G J A p θ) :
    ∃ (y : M) (w : Tw y), (⟨y,w⟩ : TM) ∈ spinSet G J A p θ ∧
      σ * f x < σ * f y ∧ σ * ricciTensor G x u u < σ * ricciTensor G y w w := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  change G.inner x u u = 1 ∧ x ∈ fixedComponent A p ∧ turns J A θ x u at hu
  obtain ⟨γ,hγ,hg,h₀,hv,hfix⟩ := fixed_geodesic hc A ha (fixed_apply hu.2.1) v hA
  subst x
  have hv' : mfderiv Iᵣ I₁ γ 0 (1:ℝ) = v := hv
  rw [← hv'] at hi
  obtain ⟨U,hU,hU'⟩ := line_transport hk hγ u
  subst u
  have hh := hu.2.2.transport hγ ha hfix (U := U)
    (hU'.mono fun _ ht => ⟨ht.1,ht.2.1⟩)
  obtain ⟨hl,hr⟩ := hi.along hk hs hb hγ hg hu.1 (U := U) (hU'.mono fun _ ht => ht.1)
  obtain ⟨s,ht,hL,hR,hS⟩ := (hh.and (hl.and (hr.and
    (hU'.filter_mono nhdsWithin_le_nhds)))).exists
  exact ⟨γ s,U s,⟨hS.2.2.trans hu.1,fixed_path hu.2.1 hγ.continuous rfl hfix s,ht⟩,hL,hR⟩

end Soliton
end AncientKRF
end
