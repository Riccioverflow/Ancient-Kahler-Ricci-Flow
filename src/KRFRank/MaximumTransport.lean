import KRFRank.SupportTransport
import KRFRank.MaximumEverywhere

/-! # Parallel invariance of the directions attaining the maximum holomorphic sectional curvature -/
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


open DifferentialGeometry.Geometry.Connection.ParallelTransport
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace I (γ t)} {s b : ℝ}


omit [T2Space M] [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem unit_pair_line (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (h : 1 ≤ g.inner x u v * g.inner x u v) :
    ∃ r : ℝ, r^2 = 1 ∧ u = r • v := by
  let r := g.inner x u v
  have he : u = r • v := by
    by_contra hn
    have hh := g.pos x _ (sub_ne_zero.mpr hn)
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
      g.symm x v u,hu,hv,r] at hh
    linarith
  refine ⟨r,?_,he⟩
  rw [he] at hu
  simpa only [map_smul,smul_apply,smul_eq_mul,hv,mul_one,sq] using hu

variable [CompactSpace M] [ConnectedSpace M]

theorem HorizontalSet.maximal_iff (h : HorizontalSet g (maxDirections g J m))
    (hk : IsKahler g J) (hu : g.inner x u u = 1)
    (hB : ∀ v w, formAt B x v w = g.inner x u v * g.inner x u w) :
    holOn g J ⟨x,u⟩ = m ↔ 1 ≤ fiberSupport (maxDirections g J m) B x := by
  constructor
  · intro hm
    have ht : formAt B x u u ≤ fiberSupport (maxDirections g J m) B x :=
      h.le_support B (p := ⟨x,u⟩) ⟨hu,hm⟩
    rwa [hB,hu,mul_one] at ht
  intro ht
  obtain ⟨v,hv,he⟩ := h.support_attained B x
  change formAt B x v v = _ at he
  rw [← he,hB] at ht
  obtain ⟨r,hr,hv'⟩ := unit_pair_line hu (v := v) hv.1 ht
  change bisec (paperRm g x) (J x) u u = m
  rw [hv',(hk.identities x).hol_scale (paperRm_smul g x),
    show r^4 = 1 by rw [show 4 = 2*2 by decide,pow_mul,hr,one_pow],one_mul]
  exact hv.2

theorem HorizontalSet.transport_iff (h : HorizontalSet g (maxDirections g J m))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t)
    (t : ℝ) (ht : t ∈ Icc 0 b) :
    (⟨γ t,U t⟩ : TM) ∈ maxDirections g J m ↔
      (⟨γ 0,U 0⟩ : TM) ∈ maxDirections g J m := by
  have he := Stationary.inner_const hγ hU hU t ht
  change g.inner (γ t) (U t) (U t) = 1 ∧ holOn g J ⟨γ t,U t⟩ = m ↔
    g.inner (γ 0) (U 0) (U 0) = 1 ∧ holOn g J ⟨γ 0,U 0⟩ = m
  rw [he]
  refine and_congr_right fun hu => ?_
  choose A ha hd using fun r => normal_line_form g (γ r) (U r)
  rw [h.maximal_iff hk (he.trans hu) (ha t),h.maximal_iff hk hu (ha 0),
    h.support_along hγ hb hU A ha hd t ht]

end AncientKRF.TwoPlanes
end
