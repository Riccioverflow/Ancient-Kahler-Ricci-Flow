import FullKRF.PicTwistTransport

/-! # Smoothness of the induced action and vanishing covariant derivative of the associated form -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
namespace TwistField
variable (hl : TwistField G L) (h : ParallelNull G) (hc : UniqueTwist G)
include hl h hc

omit [SigmaCompactSpace M] in
theorem slots : TransportedSlots G (fun _ _ => True) hl.tensor := by
  intro γ hγ z _
  obtain ⟨U,hu,du,pu⟩ := Construction.exists_parallel_transport_on_Icc G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) zero_lt_one (z 0)
  obtain ⟨V,hv,dv,pv⟩ := Construction.exists_parallel_transport_on_Icc G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) zero_lt_one (z 1)
  have hU : ∀ t ∈ Icc (0:ℝ) 1, Stationary G γ U t := fun t ht => ⟨du t ht,pu t ht⟩
  have hV : ∀ t ∈ Icc (0:ℝ) 1, Stationary G γ V t := fun t ht => ⟨dv t ht,pv t ht⟩
  let W := ![U,V]
  have he (t : ℝ) : (fun i => W i t) = vec2 (I := Iₙ) (U t) (V t) := by
    funext i; fin_cases i <;> rfl
  have hz : vec2 (I := Iₙ) (U 0) (V 0) = z := by
    rw [hu,hv]
    funext i; fin_cases i <;> rfl
  refine ⟨W,(he 0).trans hz,?_,?_⟩
  · intro i; fin_cases i <;> first | exact hU | exact hV
  intro t ht
  refine ⟨trivial,?_⟩
  rw [he,← hz,hl.value,hl.value]
  rcases ht.1.eq_or_lt with rfl | hp
  · rfl
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  exact hl.local_along h hc hγ hp (U := U) (V := V) (fun _ hr => hU _ (hsub hr))
    (fun _ hr => hV _ (hsub hr))

theorem parallel_tensor [CompactSpace M] [NeZero n] (x : M) :
    metricNabla0S G hl.tensor x = 0 := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  ext z
  change metricNabla0S G hl.tensor x z = 0
  have he := (hl.slots h hc).derivative (x := x) (z := Fin.tail z) trivial (z 0)
  rwa [Fin.cons_self_tail] at he

end TwistField

omit [SigmaCompactSpace M]
variable [T2Space (TangentBundle (𝓡 n) M)] [LocallyPathConnectedSpace M]

theorem TwistField.action (hl : TwistField G L) (h : ParallelNull G)
    (Y : ∀ y : M, TangentSpace Iₙ y)
    (hy : ContMDiff Iₙ ((𝓡 n).prod 𝓘(ℝ, Eₙ)) ∞ (T% Y)) :
    ContMDiff Iₙ ((𝓡 n).prod 𝓘(ℝ, Eₙ)) ∞ (T% (fun y => L y (Y y))) := by
  intro x
  obtain ⟨s,hx,ho,_,X,hX⟩ := moving_frame h x
  let U : SmoothField Iₙ M := ⟨Y,hy⟩
  let W : SmoothField Iₙ M := ∑ i, sectionSmul (fun y => G.inner y (L y (Y y)) (X i y))
    (hl.smooth U (X i)) (X i)
  refine (W.contMDiff x).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hx] with y hy'
  let f := fun i => X i y
  have hf : ∀ i j, G.inner y (f i) (f j) = if i = j then 1 else 0 := hX.orth y hy'
  have hi : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (G.inner y (f i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,hf] using hh
  have hdim : Fintype.card (Fin rnk) = Module.finrank ℝ (TangentSpace Iₙ y) := Fintype.card_fin _
  let e := basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have he : ⇑e = f := coe_basisOfLinearIndependentOfCardEqFinrank' f hi hdim
  have he' : ∀ i j, G.inner y (e i) (e j) = if i = j then 1 else 0 := by rwa [he]
  have hw : L y (Y y) = W y := by
    unfold W
    rw [ContMDiffSection.finset_sum_apply]
    simpa only [he,f,sectionSmul_apply,G.symm y (L y (Y y))] using
      (orth_coordinates e he' (L y (Y y))).symm
  exact congrArg (fun w : TangentSpace Iₙ y => (⟨y,w⟩ : TangentBundle Iₙ M)) hw

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
