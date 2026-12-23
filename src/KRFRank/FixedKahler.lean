import KRFRank.FixedChain
import KRFRank.FixedRegular
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule

/-! # The induced complex structure is Kähler -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E




open Rectangles
variable {y : fixedComponent A p} {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)
local notation "Ik" => 𝓘(ℝ,Vk)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {b : SmoothRiemannianMetric (𝓡 k) N} {i : N → M}

open Connection.ParallelTransport.AlongCurve
open Connection.ParallelTransport.Derivative
open Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Parallel


variable [T2Space N] [T2Space M] {K : TangentJ (𝓡 k) N}

theorem FixedInclusion.kahler (h : FixedInclusion g A b i) (hk : IsKahler g J)
    (hh : Intertwines J i K) : IsKahler b K := by
  refine ⟨h.square hk hh,h.orthogonal hk hh,h.smooth hk hh,?_⟩
  intro V hv z u
  let W := fun y => K y (V y)
  have hw := h.smooth hk hh V hv
  obtain ⟨c,hc,_,hu⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := Ik) BoundarylessManifold.isInteriorPoint u (univ_mem : univ ∈ 𝓝 z)
  have hp := (Cover.rotate_along hk (c := i ∘ c)
    (fun s => mfderiv Ik I₁ i (c s) (V (c s))) 0
    (((h.regular.contMDiff_tangentMap (m := ∞) (by simp)).comp (hv.comp hc)) 0)).2
  have ha := h.along (c := c) (fun s => W (c s)) 0 ((hw.comp hc) 0)
  have hb := h.along (c := c) (fun s => V (c s)) 0 ((hv.comp hc) 0)
  change covDerivAlong g (i ∘ c) (fun s => J (i (c s)) (mfderiv Ik I₁ i (c s) (V (c s)))) 0 =
    J (i (c 0)) (covDerivAlong g (i ∘ c) (fun s => mfderiv Ik I₁ i (c s) (V (c s))) 0) at hp
  simp_rw [← hh _ _] at hp
  erw [ha,hb,← hh] at hp
  have he := h.inj _ hp
  erw [Variation.Covariant.covDerivAlong_restrict_eq_leviCivita b c W 0 hc
    (hw.mdifferentiableAt (by decide)),
    Variation.Covariant.covDerivAlong_restrict_eq_leviCivita b c V 0 hc
    (hv.mdifferentiableAt (by decide))] at he
  exact (congrArg (fun q : TangentBundle Ik N => leviCivitaConnection b W q.1 q.2)
    hu).symm.trans (he.trans
      (congrArg (fun q : TangentBundle Ik N => K q.1 (leviCivitaConnection b V q.1 q.2)) hu))

theorem FixedInclusion.connection (h : FixedInclusion g A b i)
    (V : ∀ z : N, TangentSpace Ik z) (X : ∀ y : M, TangentSpace I₁ y)
    (hv : ContMDiff Ik (Ik).tangent ∞ (T% V)) (hx : ContMDiff I₁ (I₁).tangent ∞ (T% X))
    (he : ∀ z, mfderiv Ik I₁ i z (V z) = X (i z)) (z : N) (u : TangentSpace Ik z) :
    mfderiv Ik I₁ i z (leviCivitaConnection b V z u) =
      leviCivitaConnection g X (i z) (mfderiv Ik I₁ i z u) := by
  obtain ⟨c,hc,_,hu⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := Ik) BoundarylessManifold.isInteriorPoint u (univ_mem : univ ∈ 𝓝 z)
  have ha := h.along (c := c) (fun s => V (c s)) 0 ((hv.comp hc) 0)
  simp_rw [he] at ha
  erw [Variation.Covariant.covDerivAlong_restrict_eq_leviCivita b c V 0 hc
    (hv.mdifferentiableAt (by decide)),
    Variation.Covariant.covDerivAlong_restrict_eq_leviCivita g (i ∘ c) X 0 (h.regular.comp hc)
    (hx.mdifferentiableAt (by decide)),
    mfderiv_comp_apply 0 (h.regular.mdifferentiableAt (by decide))
      (hc.mdifferentiableAt (by decide))] at ha
  exact (congrArg (fun q : TangentBundle Ik N =>
    mfderiv Ik I₁ i q.1 (leviCivitaConnection b V q.1 q.2)) hu).symm.trans
      (ha.symm.trans (congrArg (fun q : TangentBundle Ik N =>
        leviCivitaConnection g X (i q.1) (mfderiv Ik I₁ i q.1 q.2)) hu))

end AncientKRF.Soliton
end
