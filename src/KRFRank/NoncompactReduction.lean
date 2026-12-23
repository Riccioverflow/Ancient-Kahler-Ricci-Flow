import KRFRank.Decomposition
import KRFRank.RankCompact

/-! # Strict positive bisectional curvature for a smallest noncompact positive Ricci factor -/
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

namespace Product.RicciFactor
variable (C : RicciFactor.{u} n κ)

theorem dimension_of_noncompact (hn : ¬ CompactSpace C.N) : 6 ≤ n :=
  le_of_not_gt (fun hl => hn (C.compact_small C.even hl))

theorem strict_of_irreducible (hn : ¬ CompactSpace C.N) (hi : ¬ C.Decomposes) :
    (∃ b < (0:ℝ), ∀ t ≤ b, StrictBK (C.flow.S.metric t) C.complex) ∧
    ∀ p, ¬ SphereAt C.complex p := by
  have hd := C.dimension_of_noncompact hn
  have hf : ¬ ∃ m, Rectangles.Fixed C.flow m := by
    rintro ⟨m,hm⟩
    exact hi (C.decomposes_of_fixed hm)
  exact ⟨(C.fixed_or_strict (by omega) hn).resolve_left hf,fun _ h =>
    hf (C.fixed_of_sphere (by omega) hn h)⟩

theorem smaller_noncompact (hn : ¬ CompactSpace C.N) (hd : C.Decomposes) :
    ∃ (d : ℕ) (c : ℝ) (B : RicciFactor.{u} d c), d < n ∧ ¬ CompactSpace B.N := by
  obtain ⟨k,l,a,b,L,R,hk,hl,he,e,_⟩ := hd
  by_cases hL : CompactSpace L.N
  · exact ⟨l,b,R,by omega,fun hR => hn (e.surjective.compactSpace e.contMDiff.continuous)⟩
  exact ⟨k,a,L,by omega,hL⟩

theorem strict_noncompact_six (hn : ¬ CompactSpace C.N) (hd : n = 6) :
    (∃ b < (0:ℝ), ∀ t ≤ b, StrictBK (C.flow.S.metric t) C.complex) ∧
    ∀ p, ¬ SphereAt C.complex p := by
  apply C.strict_of_irreducible hn
  intro h
  obtain ⟨d,c,B,hle,hB⟩ := C.smaller_noncompact hn h
  have := B.dimension_of_noncompact hB
  omega

theorem irreducible_noncompact (hn : ¬ CompactSpace C.N) :
    ∃ (d : ℕ) (c : ℝ) (B : RicciFactor.{u} d c), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      ¬ CompactSpace B.N ∧ ¬ B.Decomposes ∧
      (∃ b < (0:ℝ), ∀ s ≤ b, StrictBK (B.flow.S.metric s) B.complex) ∧
      ∀ p, ¬ SphereAt B.complex p := by
  induction n using Nat.strong_induction_on generalizing κ with
  | ind n ih =>
    by_cases hd : C.Decomposes
    · obtain ⟨d,c,B,hlt,hB⟩ := C.smaller_noncompact hn hd
      obtain ⟨j,a,L,hj,hjd,hL⟩ := ih d hlt B hB
      exact ⟨j,a,L,hj,hjd.trans hlt.le,hL⟩
    exact ⟨n,κ,C,C.dimension_of_noncompact hn,le_rfl,C.even,hn,hd,
      C.strict_of_irreducible hn hd⟩

end Product.RicciFactor

end AncientKRF
end
