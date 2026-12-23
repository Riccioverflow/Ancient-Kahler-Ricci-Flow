import FullKRF.CompactBlock

/-! # Holomorphic isometric splitting on the whole ancient time interval -/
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

open Factor
namespace CompactBlock

structure Split (C A B : CompactBlock.{u}) where
  dim : A.d + B.d = C.d
  e : (A.X × B.X) ≃ₘ⟮(𝓡 A.d).prod (𝓡 B.d),𝓡 C.d⟯ C.X
  holomorphic : Preserves e C.J A.J B.J
  metric : ∀ t ≤ 0, pullbackMetricCross (C.F.S.metric t) e =
    (A.F.S.metric t).prod (B.F.S.metric t)

theorem split (C : CompactBlock.{u}) (hs : ¬ NoCompactSplit C.g) :
    ∃ A B, Nonempty (Split C A B) := by
  by_contra h
  apply hs
  intro l r _ _ N Y _ _ _ _ _ _ _ _ _ _ _ _ g k e he
  have hd : l + r = C.d := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin r)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin C.d)) :=
      (e.mfderivToContinuousLinearEquiv (by simp) (Classical.arbitrary (N × Y))).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_prod,finrank_euclideanSpace_fin] using hdim
  obtain ⟨A,B,hj⟩ := holomorphic_of_positive e he (C.sol.kahler 0 le_rfl)
    (C.sol.compact_ricci_positive 0 le_rfl)
  obtain ⟨g',k',_,_,hp⟩ := fixed_product e he hj C.sol.kahler C.sol.bk
  obtain ⟨L,R,c,b,hL,hR,ht⟩ := kappa_of_fixed_product C.sol e hj hp
  let P : CompactBlock.{u} := { d := l, X := N, F := L, J := A, c := c, sol := hL }
  let Q : CompactBlock.{u} := { d := r, X := Y, F := R, J := B, c := b, sol := hR }
  exact h ⟨P,Q,⟨⟨hd,e,hj,ht⟩⟩⟩

theorem Split.scalar {C A B : CompactBlock.{u}} (s : Split C A B) :
    C.scalar = A.scalar + B.scalar := by
  let p : A.X × B.X := Classical.arbitrary _
  have he : localPullMetric C.g s.e s.e.isLocalDiffeomorph =
      pullbackMetricCross C.g s.e := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    rfl
  rw [← C.constant (s.e p),← metricScalarAt_localPull _ _ s.e.isLocalDiffeomorph,
    he,s.metric 0 le_rfl,metricScalarAt_productMetric]
  exact congrArg₂ (· + ·) (A.constant _) (B.constant _)

/-- A parenthesized de Rham product with explicit maps, including the
induced complex structures and all the time slices. -/
inductive Decomposition : CompactBlock.{u} → Type (u+1) where
  | atom (C : CompactBlock.{u}) (h : NoCompactSplit C.g) : Decomposition C
  | split {C A B : CompactBlock.{u}} (s : Split C A B)
      (l : Decomposition A) (r : Decomposition B) : Decomposition C

theorem decomposes (C : CompactBlock.{u}) : Nonempty (Decomposition C) := by
  suffices ∀ d, ∀ A : CompactBlock.{u}, A.d = d → Nonempty (Decomposition A) from this C.d C rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A hd
    by_cases h : NoCompactSplit A.g
    · exact ⟨.atom A h⟩
    obtain ⟨P,Q,⟨s⟩⟩ := A.split h
    have hsum := s.dim
    have hl := NeZero.ne P.d
    have hr := NeZero.ne Q.d
    obtain ⟨l⟩ := ih P.d (by omega) P rfl
    obtain ⟨r⟩ := ih Q.d (by omega) Q rfl
    exact ⟨.split s l r⟩

end CompactBlock

end Paper
end AncientKRF
end
