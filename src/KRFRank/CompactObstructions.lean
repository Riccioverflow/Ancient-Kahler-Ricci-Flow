import KRFRank.DominatedFactor
import KRFRank.StrictObstruction

/-! # Reduction of both branches to compact geometric witnesses -/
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



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem Product.RicciFactor.compact_limit_obstruction (C : RicciFactor.{u} n κ)
    (hn : ¬ CompactSpace C.N) {b : ℝ} (hb : b ≤ 0)
    (hp : StrictBK (C.flow.S.metric b) C.complex) :
    ∃ (d : ℕ) (c : ℝ) (D : RicciFactor.{u} d c),
      4 ≤ d ∧ d + 2 ≤ n ∧ Even d ∧ CompactSpace D.N ∧
      Sphere.Curved (D.flow.S.metric 0) D.complex ∧ ¬ DominatedSphere D.complex := by
  have hd := C.dimension_of_noncompact hn
  let T := fun i : ℕ => (i:ℝ)+1
  have ht (i : ℕ) : 0 < T i := by unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let p := Classical.arbitrary C.N
  have he : ¬ ∀ x, ComplexEuclidean C.flow C.complex x := fun h =>
    C.nonflat (by omega) p (h p)
  obtain ⟨P,_,_,_,h⟩ := (flat_or_blowdown C.solution p ht hu).resolve_left he
  obtain ⟨_,G,d,k,c,D,_,_,_,hev,_,_,hr,_,hc,ha,hm⟩ := h.product C.solution
  have hh := h.rank_bounds_of_strict C.solution hn hb hp P.basepoint
  rw [hr] at hh
  exact ⟨d,c,D,hh.1,hh.2,hev,hc,ha,h.no_dominated_factor C.solution hn hb hp hm⟩

/-- Both possible witnesses to failure now live on compact manifolds. -/
theorem AncientFlow.KappaSolution.compact_obstructions (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) (p : M) :
    (∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a),
      8 ≤ d ∧ d ≤ ricciRank (F.S.metric t) p ∧ Even d ∧
      CompactSpace B.N ∧ ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯),
        StrictShrinker g B.complex f ∧
        (∃ x y, metricScalarAt g x ≠ metricScalarAt g y) ∧ ∃ x y, f x ≠ f y) ∨
    (∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a),
      4 ≤ d ∧ d + 2 ≤ ricciRank (F.S.metric t) p ∧ Even d ∧
      CompactHermitianSymmetric B.flow B.complex ∧
      Sphere.Curved (B.flow.S.metric 0) B.complex ∧ ¬ DominatedSphere B.complex) := by
  rcases h.strict_obstruction hf ht p with H | ⟨j,_,C,_,hle,_,hn,_,⟨b,hb,hp⟩,_⟩
  · exact .inl H
  obtain ⟨d,c,D,h₄,hd,hev,hc,ha,hD⟩ := C.compact_limit_obstruction hn hb.le (hp b le_rfl)
  by_cases hc' : Classification D.flow D.complex
  · have hs := (D.symmetric_iff_parallel (by omega)).mpr
      (D.solution.classification_iff_parallel_past.mp hc')
    exact .inr ⟨d,c,D,h₄,hd.trans hle,hev,hs,ha,hD⟩
  obtain ⟨m,a,B,h₆,hm,he,hB,g,f,hs,hg,hn⟩ := (D.solution.compact_failure hc').strict_shrinker
  have h₈ : 8 ≤ m := by
    by_contra! hl
    obtain ⟨j,hj⟩ := he
    let : NeZero m := ⟨by omega⟩
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy (hs.constant_six (by omega) x y)
  exact .inl ⟨m,a,B,h₈,by omega,he,hB,g,f,hs,hg,hn⟩

theorem AncientFlow.KappaSolution.curve_obstruction_six (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric t) p < 8) :
    ricciRank (F.S.metric t) p = 6 ∧
    ∃ (a : ℝ) (B : RicciFactor.{u} 4 a),
      CompactHermitianSymmetric B.flow B.complex ∧
      Sphere.Curved (B.flow.S.metric 0) B.complex ∧ ¬ DominatedSphere B.complex := by
  have he := (h.strict_obstruction_lt_eight hf ht hr).1
  rcases h.compact_obstructions hf ht p with ⟨_,_,_,ha,hb,_⟩ | ⟨d,a,B,ha,hb,_,hB⟩
  · omega
  have hd : d = 4 := by omega
  subst hd
  exact ⟨he,a,B,hB⟩

end AncientKRF
end
