import KRFRank.DerivativeKahler
import KRFRank.TransverseOperator

/-! # First variation on two null directions of a bisectional row -/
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
variable (h : MaxFamily g J c)
include h

omit [ConnectedSpace M] in
theorem null_derivative (hv : bisec T (j) u v = 0) (p : TangentSpace I x) :
    D p u (j u) v (j v) = 0 := by
  obtain ⟨γ,hγ,rfl,hp⟩ := curve_with_velocity g x p
  change mfderiv Iᵣ I γ 0 (1:ℝ) = p at hp
  subst p
  obtain ⟨U,rfl,hU⟩ := line_transport h.kahler hγ u
  obtain ⟨V,rfl,hV⟩ := line_transport h.kahler hγ v
  have hd := derivative_paper hγ hU.self_of_nhds.1 hU.self_of_nhds.2.1
    hV.self_of_nhds.1 hV.self_of_nhds.2.1
  have hm : IsLocalMin (fun t => bisec (paperRm g (γ t)) (J (γ t)) (U t) (V t)) 0 :=
    Eventually.of_forall fun t => le_trans hv.le (h.bk _ _ _)
  exact neg_eq_zero.mp (hm.hasDerivAt_eq_zero hd)

omit [ConnectedSpace M] in
theorem null_pair_derivative (hu : MaxLine g J u c)
    (hv : bisec T (j) u v = 0) (hw : bisec T (j) u w = 0) (p : TangentSpace I x) :
    D p u (j u) v (j w) = 0 := by
  have k := h.kahler.identities x
  let L := k.bisectionRow (paperRm_smul g x) u
  have h₁ (t : TangentSpace I x) : L v t = 0 := null_row hu hv t
  have h₂ (t : TangentSpace I x) : L w t = 0 := null_row hu hw t
  have hn : bisec T (j) u (v+w) = 0 := by
    change L (v+w) (v+w) = 0
    have hs (a b) : L a b = L b a := k.bisectionRow_symm (paperRm_smul g x) u a b
    rw [map_add,hs _ v,hs _ w,h₁,h₂,zero_add]
  have d := derivative_identities h.kahler p
  let M₁ := d.bisectionRow (dRm_smul g x p) u
  have ha : M₁ v v = 0 := h.null_derivative hv p
  have hb : M₁ w w = 0 := h.null_derivative hw p
  have hc : M₁ (v+w) (v+w) = 0 := h.null_derivative hn p
  have hs (a b) : M₁ a b = M₁ b a := d.bisectionRow_symm (dRm_smul g x p) u a b
  rw [map_add,hs _ v,hs _ w,map_add,map_add,ha,hb,hs w v] at hc
  change M₁ v w = 0
  linarith

end MaxFamily

end AncientKRF.TwoPlanes
end
