import KRFRank.FixedGradient

/-! # Intrinsic Hamiltonian data of a connected fixed component -/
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



open Sphere.Dolbeault

structure FixedHamiltonian (h : StrictShrinker G J f) (t : ℝ)
    {l : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
    [IsManifold (𝓡 l) ∞ N] [T2Space N]
    (b : SmoothRiemannianMetric (𝓡 l) N) (K : TangentJ (𝓡 l) N)
    (F : C^∞⟮𝓡 l,N;ℝ⟯) (i : N → M) : Prop where
  incl : FixedInclusion G (action h.kahler f t) b i
  intertwines : Intertwines J i K
  kahler : IsKahler b K
  positive : StrictBK b K
  potential : ∀ z, F z = f (i z)
  hol : HolField b K (gradG b F)
  grad : ∀ z, mfderiv (𝓡 l) I₁ i z (gradFun b F z) = gradFun G f (i z)
  hess : ∀ z v, mfderiv (𝓡 l) I₁ i z (leviCivitaConnection b (gradG b F) z v) =
    leviCivitaConnection G (gradG G f) (i z) (mfderiv (𝓡 l) I₁ i z v)

omit [SigmaCompactSpace M] in
theorem StrictShrinker.fixed_hamiltonian (h : StrictShrinker G J f) {x : M}
    (hx : gradFun G f x = 0) {t : ℝ} {l : ℕ} (hd : fixedDimension h t x = l) :
    let C := fixedComponent (action h.kahler f t) x
    CompactSpace C ∧ ConnectedSpace C ∧
      ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin l)) C,
      ∃ _ : IsManifold (𝓡 l) ∞ C, ∃ b : SmoothRiemannianMetric (𝓡 l) C,
      ∃ K : TangentJ (𝓡 l) C, ∃ F : C^∞⟮𝓡 l,C;ℝ⟯, FixedHamiltonian h t b K F Subtype.val := by
  let A := action h.kahler f t
  let C := fixedComponent A x
  have h₀ := action_fixed h.kahler hx t
  let : CompactSpace C := isCompact_iff_compactSpace.mp (fixed_compact A.continuous h₀)
  have hcon : ConnectedSpace C := isConnected_iff_connectedSpace.mp
    ⟨⟨x,fixed_mem h₀⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨c,u,b,hi⟩ := h.fixed_manifold hx hd
  obtain ⟨K,hK⟩ := hi.complex (h.action_complex t)
  have hf (z : C) : (gradFun G f z.val : Eu) ∈ fixedModel A z.val :=
    grad_return h.soliton (hk := h.kahler) (t := t) (hi.fixed z)
  exact ⟨inferInstanceAs (CompactSpace C),hcon,c,u,b,K,hi.pull f,hi,hK,
    hi.kahler h.kahler hK,hi.positive hK h.positive,fun _ => rfl,
    hi.hol hf hK h.hol_field,hi.gradient hf,hi.hessian hf⟩

end Soliton

end AncientKRF
end
