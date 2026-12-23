import KRFRank.HorizontalNullPairs
import KRFRank.MixedTransport
import KRFRank.MixedPeak
import KRFRank.PlaneJacobiMatrix

/-! # Null bisections are invariant under parallel translation on a compact ancient flow -/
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

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}


open DifferentialGeometry.Geometry.Connection.ParallelTransport
variable {γ : ℝ → M} {U V : ∀ s, TangentSpace I (γ s)} {s b : ℝ}

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.unit_transport [CompactSpace M] (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t)
    (hu : g.inner (γ 0) (U 0) (U 0) = 1) (hv : g.inner (γ 0) (V 0) (V 0) = 1)
    (s : ℝ) (hs : s ∈ Icc 0 b) :
    bisec (paperRm g (γ s)) (J (γ s)) (U s) (V s) = 0 ↔
      bisec (paperRm g (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 := by
  have hu' := (Stationary.inner_const hγ hU hU s hs).trans hu
  have hv' := (Stationary.inner_const hγ hV hV s hs).trans hv
  choose A ha hd using fun r => normal_mixed_form g (γ r) (U r) (V r)
  rw [h.detect hk hu' hv' (ha s),h.detect hk hu hv (ha 0),
    h.support_along hγ hb hU hV A ha hd s hs]

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.transport [CompactSpace M] (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t)
    (s : ℝ) (hs : s ∈ Icc 0 b) :
    bisec (paperRm g (γ s)) (J (γ s)) (U s) (V s) = 0 ↔
      bisec (paperRm g (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 := by
  have hz (W : ∀ t, TangentSpace I (γ t)) (hW : ∀ t ∈ Icc 0 b, Stationary g γ W t)
      (hw : W 0 = 0) : W s = 0 := by
    by_contra hn
    have hp := g.pos _ _ hn
    rw [Stationary.inner_const hγ hW hW s hs,hw,map_zero] at hp
    exact lt_irrefl _ hp
  have hzero (y : M) (w : TangentSpace I y) : bisec (paperRm g y) (J y) 0 w = 0 := by
    simpa using (hk.identities y).bisec_smul (paperRm_smul g y) 0 (0 : TangentSpace I y) w
  by_cases hu : U 0 = 0
  · rw [hz U hU hu,hu,hzero,hzero]
  by_cases hv : V 0 = 0
  · rw [hz V hV hv,hv,(hk.identities (γ s)).b_symm,(hk.identities (γ 0)).b_symm,hzero,hzero]
  obtain ⟨c,hc,hc'⟩ := unit_scale hu g
  obtain ⟨d,hd,hd'⟩ := unit_scale hv g
  have he := h.unit_transport hk hγ hb (U := fun r => c • U r) (V := fun r => d • V r)
    (fun t ht => (hU t ht).smul c) (fun t ht => (hV t ht).smul d) hc' hd' s hs
  simpa only [scale_bisection hk,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),hc.ne',hd.ne',
    false_or] using he

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M}

theorem null_parallel [CompactSpace M] (hk : F.Kahler J) (hb : F.HasBK J) {t : ℝ} (ht : t < 0)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hd : 0 < b)
    (hU : ∀ r ∈ Icc 0 b, Stationary (F.S.metric t) γ U r)
    (hV : ∀ r ∈ Icc 0 b, Stationary (F.S.metric t) γ V r)
    (s : ℝ) (hs : s ∈ Icc 0 b) :
    bisec (paperRm (F.S.metric t) (γ s)) (J (γ s)) (U s) (V s) = 0 ↔
      bisec (paperRm (F.S.metric t) (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 :=
  (horizontal_nullPairs hk hb ht).transport (hk t ht.le) hγ hd hU hV s hs


end AncientKRF.TwoPlanes
end
