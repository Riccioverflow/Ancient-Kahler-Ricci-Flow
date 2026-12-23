import KRFRank.NonpositiveCount
import KRFRank.CriticalSubset

/-! # Transporting signed Hessian eigenframes to the induced Hamiltonian -/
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



omit [SigmaCompactSpace M] in
theorem nonpositive_frame (D : FixedHamiltonian h t b K F i)
    (H : FastSlice h p q r) {a : M → Fin Rk → ℝ} (ha : WeightEnumeration G a)
    {x : M} (hx : gradFun G f x = 0) (z : N) (hz : gradFun b F z = 0)
    (hc : i z ∈ fixedComponent (action h.kahler f 1) x) (σ : ℝ) :
    NonpositiveFrame b (signed σ F) z (signedCount (a x) σ t) := by
  classical
  obtain ⟨e,he,hu⟩ := ha x
  have hh := (D.critical z).mp hz
  obtain ⟨v,hv,hw⟩ := H.transport_weights hx hh hc he hu
  let S := Finset.univ.filter fun j => σ*a x j ≤ 0 ∧ Real.cos (a x j*t) = 1
  let L := mfderiv (𝓡 l) I₁ i z
  have hf (j : S) : ∃ w : TangentSpace (𝓡 l) z, L w = v j.val := by
    apply D.incl.full
    have ht := (Finset.mem_filter.mp j.property).2.2
    have hs := Real.sin_sq_add_cos_sq (a x j.val*t)
    rw [ht] at hs
    change (mfderiv I₁ I₁ (action h.kahler f t) (i z) (v j.val) : Eu) = (v j.val : Eu)
    rw [(hw _).linearization h.kahler h.soliton hh,ht,show Real.sin (a x j.val*t) = 0 by
      nlinarith,one_smul,zero_smul,add_zero]
  choose w hW using hf
  let τ : Fin (signedCount (a x) σ t) ≃ S :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun j => w (τ j),fun j k => ?_,fun j => ?_⟩
  · rw [D.incl.metric]
    change G.inner (i z) (L (w (τ j))) (L (w (τ k))) = _
    rw [hW,hW,hv]
    simp only [Subtype.val_inj,τ.injective.eq_iff]
  refine ⟨σ*a x (τ j).val,Eigen.signed_mul ?_ _,(Finset.mem_filter.mp (τ j).property).2.1⟩
  rw [D.eigen]
  change Weight G (i z) (L (w (τ j))) _
  rw [hW]
  exact hw _


omit [SigmaCompactSpace M] in
theorem piece [CompactSpace N] (D : FixedHamiltonian h t b K F i)
    (H : FastSlice h p q r) {a : M → Fin Rk → ℝ} (ha : WeightEnumeration G a)
    {x : N} (hx : gradFun b F x = 0) {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    ∃ S : Set N, CriticalSubset b (signed σ F) S (σ * F x) (signedCount (a (i x)) σ t) ∧
      ∀ z ∈ S, i z ∈ fixedComponent (action h.kahler f s) (i x) := by
  let C := fun u => fixedComponent (action h.kahler f u) (i x)
  let S := criticalLevel b F (F x) ∩ i ⁻¹' C 1 ∩ i ⁻¹' C s
  have hx' := (D.critical x).mp hx
  have hc (u) : IsClosed (i ⁻¹' C u) :=
    (fixed_compact (action h.kahler f u).continuous
      (action_fixed h.kahler hx' u)).isClosed.preimage D.incl.regular.continuous
  refine ⟨S,⟨?_,?_,?_,?_,?_,?_⟩,fun _ hy => hy.2⟩
  · exact ⟨x,⟨⟨hx,rfl⟩,fixed_mem (action_fixed h.kahler hx' 1)⟩,
      fixed_mem (action_fixed h.kahler hx' s)⟩
  · exact ((criticalLevel_compact D.kahler F (F x)).inter_right (hc 1)).inter_right (hc s)
  · exact fun y hy => (signed_critical b F hσ y).mpr hy.1.1.1
  · exact fun _ hy => congrArg (σ * ·) hy.1.1.2
  · intro y hy
    have hi := (D.incl.regular y).continuousAt
    filter_upwards [hi.eventually (h.near_component hy.1.2),
      hi.eventually (h.near_component hy.2),
      hi.eventually (h.near_value ((D.critical y).mp hy.1.1.1))] with z hz₁ hz₂ hz
    intro hw
    have hw' := (signed_critical b F hσ z).mp hw
    have hu := (D.critical z).mp hw'
    exact ⟨⟨⟨hw',(D.potential z).trans ((hz hu).trans
      ((D.potential y).symm.trans hy.1.1.2))⟩,hz₁ hu⟩,hz₂ hu⟩
  · exact fun z hz => D.nonpositive_frame H ha hx' z hz.1.1.1 hz.1.2 σ

end FixedHamiltonian

end Soliton

end AncientKRF
end
