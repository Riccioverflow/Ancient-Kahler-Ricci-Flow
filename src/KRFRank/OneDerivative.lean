import KRFRank.TwoSlots

/-! # The covariant derivative annihilates a single maximizing direction -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

variable [CompactSpace M] [ConnectedSpace M]
variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

namespace MaxFamily
variable (h : MaxFamily g J c) (hu : MaxLine g J u c)
include h hu

theorem null_mixed_derivative (hv : bisec T (j) u v = 0)
    (p z w : TangentSpace I x) : D p u v z w = 0 := by
  obtain ⟨γ,hγ,rfl,hp⟩ := curve_with_velocity g x p
  change mfderiv Iᵣ I γ 0 (1:ℝ) = p at hp
  subst p
  obtain ⟨U,rfl,hU,hJ⟩ := transport_line_on h.kahler hγ zero_lt_one u
  obtain ⟨V,rfl,hV,hV'⟩ := transport_line_on h.kahler hγ zero_lt_one v
  obtain ⟨Z,rfl,hZ,_⟩ := transport_line_on h.kahler hγ zero_lt_one z
  obtain ⟨W,rfl,hW,_⟩ := transport_line_on h.kahler hγ zero_lt_one w
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have he (t) (ht : t ∈ Icc (0:ℝ) 1) :
      paperRm g (γ t) (U t) (V t) (Z t) (W t) = 0 := by
    have hv' : bisec (paperRm g (γ t)) (J (γ t)) (U t) (V t) = 0 :=
      (h.two_along hγ hu hU hJ hV hV' t ht).trans hv
    rw [(h.kahler.identities (γ t)).pair]
    exact h.null_curvature (h.transport hγ hU hu t ht) hv' _ _
  have hd := derivative_paper hγ (hU _ h₀) (hV _ h₀) (hZ _ h₀) (hW _ h₀)
  apply neg_eq_zero.mp
  exact (uniqueDiffOn_Icc zero_lt_one (0:ℝ) h₀).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivWithinAt_const (0:ℝ) (Icc 0 1) (0:ℝ)).congr he (he 0 h₀))

theorem mixed_action (a b p z w : TangentSpace I x) :
    D p u (j (K a b u)) z w = 0 := by
  have ht : freeSlot (twoSlots g J c) x (Fin.cons p (vec4 u (j u) z w)) := by
    rw [freeSlot,Fin.tail_cons]
    exact ⟨u,z,w,hu,rfl⟩
  have hh := h.two.prepend.curvature5 ht a b
  change D (K a b p) u (j u) z w + D p (K a b u) (j u) z w + D p u (K a b (j u)) z w +
    D p u (j u) (K a b z) w + D p u (j u) z (K a b w) = 0 at hh
  rw [h.two_derivative hu,h.two_derivative hu,h.two_derivative hu,operator_J h.kahler,
    (derivative_identities h.kahler p).exchange] at hh
  linarith only [hh]

theorem one_derivative (p v z w : TangentSpace I x) :
    D p u v z w = 0 := by
  have k := derivative_identities h.kahler p
  let f : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun y => D p u y z w
      map_add' := fun _ _ => k.add₂ _ _ _ _ _
      map_smul' := fun _ _ => k.smul_second (dRm_smul g x p) _ _ _ _ _ }
  refine h.linear_test hu f ?_ (h.two_derivative hu _ _ _) ?_
    (fun _ hn => h.null_mixed_derivative hu hn p z w) v
  · have he := k.skew u u z w
    change D p u u z w = 0
    linarith only [he]
  intro y hy ho hi
  have hh := h.mixed_action hu u (j y) p z w
  rw [h.transverse_operator hu hy ho hi,h.kahler.square,k.neg₂,neg_eq_zero] at hh
  exact hh

end MaxFamily

end AncientKRF.TwoPlanes
end
