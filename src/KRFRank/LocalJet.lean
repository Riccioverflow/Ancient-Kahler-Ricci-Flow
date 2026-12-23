import KRFRank.LocalSlots
import KRFRank.AlgebraCriterion

/-! # Infinitesimal curvature criterion from local curve variations -/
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

local notation "Iᵣ" => 𝓘(ℝ,ℝ)

local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

open Holonomy
open DifferentialGeometry.Geometry.Metric
local notation "Vx" => TangentSpace I x
local notation "EndX" => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Jx" => LinearMap.toContinuousLinearMap (J x)
variable {U : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ}

namespace LocalJet

theorem derivative_identities (hk : IsKahler g J) (p : TangentSpace I x) :
    KahlerIdentities (D p) (j) := by
  refine ⟨hk.square x,dRm_add g x p,dRm_skew g x p,dRm_pair g x p,?_,?_⟩
  all_goals
    intro a b z w
    obtain ⟨γ,hγ,rfl,hp⟩ := local_curve_with_velocity x p
    change mfderiv Iᵣ I γ 0 (1:ℝ) = p at hp
    subst p
    obtain ⟨A,rfl,hA,hA'⟩ := transport_line_on hk hγ zero_lt_one a
    obtain ⟨B,rfl,hB,hB'⟩ := transport_line_on hk hγ zero_lt_one b
    obtain ⟨Z,rfl,hZ,_⟩ := transport_line_on hk hγ zero_lt_one z
    obtain ⟨W,rfl,hW,_⟩ := transport_line_on hk hγ zero_lt_one w
    have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have dh := derivative_paper hγ (hA _ h₀) (hB _ h₀) (hZ _ h₀) (hW _ h₀)
  · have dh' := derivative_paper hγ (hB _ h₀) (hZ _ h₀) (hA _ h₀) (hW _ h₀)
    have dh'' := derivative_paper hγ (hZ _ h₀) (hA _ h₀) (hB _ h₀) (hW _ h₀)
    have he := ((dh.add dh').add dh'').unique <|
      (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq <|
        Eventually.of_forall fun t => (hk.identities (γ t)).cyclic _ _ _ _
    linarith only [he]
  have dh' := derivative_paper hγ (hA' _ h₀) (hB' _ h₀) (hZ _ h₀) (hW _ h₀)
  exact neg_injective (dh'.unique (dh.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (hk.identities (γ t)).invariant _ _ _ _)))

def covariantAction (hk : IsKahler g J) (x : M) (p a b : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  raisedAction (x := x) (J := J) g (derivative_identities hk p) (dRm_smul g x p) a b

theorem covariantAction_inner (hk : IsKahler g J) (p a b z w : Vx) :
    g.inner x w (covariantAction hk x p a b z) = D p a b z w :=
  inner_raised (derivative_identities hk p) (dRm_smul g x p) a b z w

theorem covariantAction_jet (hk : IsKahler g J) (x : M) :
    KahlerJet (J x).toContinuousLinearMap (covariantAction hk x) := by
  refine ⟨fun p => kahler_raised (derivative_identities hk p) (dRm_smul g x p) hk,?_⟩
  intro p a b
  ext z
  apply inner_ext g
  intro w
  simp only [add_apply,map_add,zero_apply,map_zero,covariantAction_inner,dRm_bianchi]

theorem derivative_zero_of_algebra (hk : IsKahler g J)
    {L : Submodule ℝ EndX} (hi : Holonomy.Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L Jx) (hc : ∀ A ∈ L, Jx * A ∈ L) (ht : QuadraticTest L)
    (hd : ∀ p a b, covariantAction hk x p a b ∈ L)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : ∀ A ∈ L, g.inner x v (A u) = 0)
    (p a b z w : Vx) : D p a b z w = 0 := by
  have hs (r c d y t : Vx) :
      g.inner x t (covariantAction hk x r c d y) = -g.inner x y (covariantAction hk x r c d t) :=
    skew_raised (derivative_identities hk r) (dRm_smul g x r) c d y t
  have hh := (covariantAction_jet hk x).vanish (kahler_metric hk x) hi hl hj hc ht hs hd hu hv he p a b
  rw [← covariantAction_inner hk,hh,zero_apply,map_zero]

variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

theorem parallel_at_of_algebra (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hr : ∀ w : Vx, w ≠ 0 → 0 < ricciTensor (F.S.metric t) x w w)
    {L : Submodule ℝ EndX} (hi : Holonomy.Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L Jx) (hc : ∀ A ∈ L, Jx * A ∈ L)
    (ha : ∀ a b, curvatureAction (hk t ht.le) x a b ∈ L)
    (hd : ∀ p a b, covariantAction (hk t ht.le) x p a b ∈ L)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : ∀ A ∈ L, (F.S.metric t).inner x v (A u) = 0)
    (p a b z w : Vx) : dRm (F.S.metric t) x p a b z w = 0 :=
  derivative_zero_of_algebra (hk t ht.le) hi hl hj hc
    (quadratic_of_positive_ricci hk hb ht hr hc ha) hd hu hv he p a b z w

end LocalJet

end AncientKRF.TwoPlanes
end
