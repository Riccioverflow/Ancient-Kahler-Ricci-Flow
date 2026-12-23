import KRFRank.ExactRank

/-! # A point as the compact factor in the time-zero covering decomposition -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

open Sphere Backward
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

open Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped Topology
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [SecondCountableTopology M]

/-- If an exact positive form exists only upstairs, the blowdown of the positive
Ricci factor still loses at least two real dimensions of Ricci rank. -/
theorem AncientFlow.KappaSolution.cover_exact_alternative (hs : F.KappaSolution J κ)
    {q : SmoothRiemannianMetric (𝓡 n) (UniversalCover M)} (hq : ExactForm q (coverJ J)) :
    (∀ x, ComplexEuclidean F J x) ∨
    ∃ (d k : ℕ) (c : ℝ) (C : RicciFactor.{u} d c),
      n = d + 2*k ∧ Even d ∧ 6 ≤ d ∧ c = κ / 4^k ∧
      (∀ t ≤ 0, ∀ x, ricciRank (F.S.metric t) x = d) ∧
      Product.Models C k F.lifted (coverJ J) ∧
      (∃ Q : SmoothRiemannianMetric (𝓡 d) C.N, ExactForm Q C.complex) ∧
      ∀ (p : C.N) (T : ℕ → ℝ) (ht : ∀ i, 0 < T i), Tendsto T atTop atTop →
        ∃ (P : PointedRiemannianManifold.{u} (𝓡 d)) (B : TangentJ (𝓡 d) P.M)
          (u : C^∞⟮𝓡 d, P.M; ℝ⟯) (V : ℕ → TangentJ (𝓡 d) P.M),
          Blowdown C.flow C.complex c p ht P B u V ∧
          ∀ x, 4 ≤ ricciRank P.metric x ∧ ricciRank P.metric x + 2 ≤ d := by
  obtain ⟨d,k,c,C,hd,hde,hc,hR,hm⟩ := hs.cover_model
  by_cases hz : d = 0
  · exact Or.inl (hs.flat_model fun t ht y => scalar_zero_of_rank_zero y ((hR t ht y).trans hz))
  obtain ⟨e,hi⟩ := hm.leaves
  have he : Dolbeault.Exact q (coverJ J) := hq
  obtain ⟨Q,hQ⟩ := he.restrict (hi 0)
  have hl := (flat_or_large_exact C.solution (q := Q) hQ).resolve_left
    (fun hf => C.not_euclidean hz (Classical.arbitrary C.N) (hf _))
  refine Or.inr ⟨d,k,c,C,hd,hde,hl,hc,hR,hm,⟨Q,hQ⟩,?_⟩
  intro p T ht hu
  obtain ⟨P,B,u,V,h⟩ := (flat_or_blowdown C.solution p ht hu).resolve_left
    (fun hf => C.not_euclidean hz p (hf p))
  exact ⟨P,B,u,V,h,h.rank_of_exact C.solution (q := Q) hQ⟩

theorem AncientFlow.KappaSolution.euclidean_of_cover_exact_rank (hs : F.KappaSolution J κ)
    {q : SmoothRiemannianMetric (𝓡 n) (UniversalCover M)} (hq : ExactForm q (coverJ J))
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 6) :
    ∀ x, ComplexEuclidean F J x := by
  apply (hs.cover_exact_alternative hq).resolve_right
  rintro ⟨d,_,_,_,_,_,hd,_,hR,_⟩
  exact hr.not_ge (hd.trans_eq (hR _ ht p).symm)

theorem AncientFlow.KappaSolution.theorem_3_3_of_cover_psh_rank (hs : F.KappaSolution J κ)
    {ρ : UniversalCover M → ℝ} (hρ : StrictPSH (F.lifted.S.metric 0) (coverJ J) ρ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 6) :
    Classification F J := by
  obtain ⟨q,hq⟩ := Dolbeault.of_strict (hs.lifted.kahler 0 le_rfl) hρ
  exact Or.inl (hs.euclidean_of_cover_exact_rank (q := q) hq ht hr)

theorem AncientFlow.KappaSolution.theorem_3_3_of_point_initial (hs : F.KappaSolution J κ)
    {ρ : UniversalCover M → ℝ} (hρ : StrictPSH (F.lifted.S.metric 0) (coverJ J) ρ)
    (hn : n < 6) : Classification F J := by
  obtain ⟨q,hq⟩ := Dolbeault.of_strict (hs.lifted.kahler 0 le_rfl) hρ
  apply Or.inl
  apply (hs.cover_exact_alternative (q := q) hq).resolve_right
  rintro ⟨d,k,_,_,hd,_,hl,_⟩
  omega

end AncientKRF
end
