import KRFRank.LocalIsometry
import KRFRank.LocalJet
import KRFRank.DerivativeMember

/-! # Curvature and its derivative preserve the algebra of zero bisections -/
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

section
variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

variable {z w : TangentSpace I x}

variable {U V Z W : ∀ s, TangentSpace I (γ s)}

omit [BoundarylessManifold I M] in
theorem LocalPairs.related (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ U s)
    (hV : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ V s)
    (hZ : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ Z s)
    (hW : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ W s)
    (he : RelatedEntries g J (x := γ 0) (U 0) (V 0) (Z 0) (W 0)) (t : ℝ) (ht : t ∈ Icc 0 1) :
    RelatedEntries g J (x := γ t) (U t) (V t) (Z t) (W t) := by
  rcases ht.1.eq_or_lt with rfl | hp
  · exact he
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  rw [stationary_endpoint hγ hp U (fun _ hr => hU _ (hsub hr)),
    stationary_endpoint hγ hp V (fun _ hr => hV _ (hsub hr)),
    stationary_endpoint hγ hp Z (fun _ hr => hZ _ (hsub hr)),
    stationary_endpoint hγ hp W (fun _ hr => hW _ (hsub hr))]
  exact (h.isometry hk hγ hp).related he
end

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

theorem LocalPairs.derivative_related (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (ha : ∀ (y : M) c d, curvatureAction hk y c d ∈ pairAlgebra g J y)
    (he : RelatedEntries g J u v z w) (p a b : Vx) :
    D p a b u v = D p a b z w := by
  obtain ⟨γ,hγ,rfl,hp⟩ := local_curve_with_velocity x p
  change mfderiv Iᵣ I γ 0 (1:ℝ) = p at hp
  subst p
  obtain ⟨A,h₁,hA,_⟩ := transport_line_on hk hγ zero_lt_one a
  obtain ⟨B,h₂,hB,_⟩ := transport_line_on hk hγ zero_lt_one b
  obtain ⟨U,hu,hU,_⟩ := transport_line_on hk hγ zero_lt_one u
  obtain ⟨V,hv,hV,_⟩ := transport_line_on hk hγ zero_lt_one v
  obtain ⟨Z,hz,hZ,_⟩ := transport_line_on hk hγ zero_lt_one z
  obtain ⟨W,hw,hW,_⟩ := transport_line_on hk hγ zero_lt_one w
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hh := derivative_paper hγ (hA _ h₀) (hB _ h₀) (hU _ h₀) (hV _ h₀)
  have hh' := derivative_paper hγ (hA _ h₀) (hB _ h₀) (hZ _ h₀) (hW _ h₀)
  rw [h₁,h₂,hu,hv] at hh
  rw [h₁,h₂,hz,hw] at hh'
  have hrel : RelatedEntries g J (x := γ 0) (U 0) (V 0) (Z 0) (W 0) := by
    rwa [hu,hv,hz,hw]
  have heq (t) (ht : t ∈ Icc (0:ℝ) 1) :
      paperRm g (γ t) (A t) (B t) (U t) (V t) = paperRm g (γ t) (A t) (B t) (Z t) (W t) := by
    have hq := h.related hk hγ hU hV hZ hW hrel t ht _ (ha _ (A t) (B t))
    rwa [curvatureAction_inner,curvatureAction_inner] at hq
  apply neg_injective
  exact (uniqueDiffOn_Icc zero_lt_one (0:ℝ) h₀).eq_deriv _ hh.hasDerivWithinAt
    (hh'.hasDerivWithinAt.congr heq (heq 0 h₀))

section
variable [T2Space (TangentBundle I M)]
theorem LocalPairs.curvature_normalizes (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) {L : EndX}
    (hl : ∀ u v, bisec T (j) u v = 0 → g.inner x v (L u) = 0)
    (hn : bisec T (j) u v = 0) (a b : Vx) :
    g.inner x v (curvatureAction hk x a b (L u)) =
      g.inner x v (L (curvatureAction hk x a b u)) := by
  obtain ⟨B,h₁,h₂⟩ := h.extend_annihilator hk hl
  have he := h.commutator hk h₂ hn a b
  dsimp only at he
  rw [h₁,h₁,g.symm x _ (L u)] at he
  rw [curvatureAction_inner,(hk.identities x).pair a b,(hk.identities x).skew (L u),
    (hk.identities x).pair v,← curvatureAction_inner hk,curvatureAction_eq,curvatureAction_eq,
    map_neg,neg_neg,map_neg,map_neg]
  linarith only [he]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M} {t : ℝ}

theorem curvature_member_local (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (x : M) (a b : TangentSpace I x) :
    curvatureAction (hk t ht.le) x a b ∈ pairAlgebra (F.S.metric t) J x := by
  have ha := curvature_annihilates hk hb ht x a b
  refine ⟨ha,fun L hL => annihilator_bracket ha hL ?_⟩
  intro u v hn
  exact (local_nullPairs hk hb ht).curvature_normalizes (hk t ht.le) hL.2 hn a b
end

theorem LocalPairs.derivative_member (h : LocalPairs g (nullPairs g J))
    (hk : IsKahler g J) (ha : ∀ (y : M) c d, curvatureAction hk y c d ∈ pairAlgebra g J y)
    (x : M) (p a b : TangentSpace I x) :
    LocalJet.covariantAction hk x p a b ∈ pairAlgebra g J x := by
  have hd {u v z w : TangentSpace I x} (he : RelatedEntries g J (x := x) u v z w) :
      g.inner x v (LocalJet.covariantAction hk x p a b u) = g.inner x w (LocalJet.covariantAction hk x p a b z) := by
    rw [LocalJet.covariantAction_inner,LocalJet.covariantAction_inner]
    exact h.derivative_related hk ha he p a b
  have h₁ : LocalJet.covariantAction hk x p a b ∈ pairAnnihilator g J x := by
    refine ⟨(kahler_raised (LocalJet.derivative_identities hk p) (dRm_smul g x p) hk).commute a b,?_⟩
    intro u v hn
    have he : RelatedEntries g J (x := x) u v u 0 := by
      intro A hA
      rw [hA.1.2 u v hn,map_zero,zero_apply]
    exact (hd he).trans (by rw [map_zero,zero_apply])
  refine ⟨h₁,fun L hL => annihilator_bracket h₁ hL ?_⟩
  intro u v hn
  obtain ⟨w,hw⟩ := adjoint_witness (x := x) g L v
  have he : RelatedEntries g J (x := x) (L u) v u w := by
    intro A hA
    have h₀ := (hA.2 L hL).2 u v hn
    change g.inner x v (A (L u) - L (A u)) = 0 at h₀
    rw [map_sub,sub_eq_zero] at h₀
    rw [hw,h₀]
  exact (hd he).trans (hw _)

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] {F : AncientFlow I M} {t : ℝ}

theorem derivative_member_local (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (x : M) (p a b : TangentSpace I x) :
    LocalJet.covariantAction (hk t ht.le) x p a b ∈ pairAlgebra (F.S.metric t) J x :=
  (local_nullPairs hk hb ht).derivative_member (hk t ht.le)
    (curvature_member_local hk hb ht) x p a b

theorem parallel_at_of_irreducible_local (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hr : ∀ w : Vx, w ≠ 0 → 0 < ricciTensor (F.S.metric t) x w w)
    (hi : Holonomy.Irreducible (pairAlgebra (F.S.metric t) J x))
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : bisec (paperRm (F.S.metric t) x) (j) u v = 0)
    (p a b z w : Vx) : dRm (F.S.metric t) x p a b z w = 0 := by
  have hj := annihilator_complex (F.S.metric t) J x
  exact LocalJet.parallel_at_of_algebra hk hb ht hr hi (normalPart_bracket _) (normalPart_complex hj)
    (normalPart_turn hj (annihilator_turn (hk t ht.le) x)) (curvature_member_local hk hb ht x)
    (derivative_member_local hk hb ht x) hu hv (fun _ hA => hA.1.2 _ _ hn) p a b z w

end AncientKRF.TwoPlanes
end
