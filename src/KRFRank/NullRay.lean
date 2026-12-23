import KRFRank.Spheres
import KRFRank.Classification
import KRFSphere.SphereNull

/-! # A geometric obstruction on the noncompact four-dimensional factor -/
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

open Sphere Backward Sphere.Ray

theorem Backward.SphereAt.real_null_ray_here [NeZero n] {p : M} (h : SphereAt J p)
    (hs : F.KappaSolution J κ) (hn : ¬ CompactSpace M) {t : ℝ} (ht : t ≤ 0) :
    RealNullRay (F.S.metric t) J p := by
  obtain ⟨_,C,a,f,hc,_,hp,hf⟩ := h
  let : CompactSpace C.N := hc.1
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (NeZero.ne n)⟩
  rw [← hp]
  exact real_of_sphere_at (F.complete t ht) (hs.kahler _ ht) (hs.bk _ ht) hn a hf (a.a 0)

theorem Backward.SphereAt.null_ray_here [NeZero n] {p : M} (h : SphereAt J p)
    (hs : F.KappaSolution J κ) (hn : ¬ CompactSpace M) {t : ℝ} (ht : t ≤ 0) :
    BisectionalNullRay (F.S.metric t) J p := by
  exact (h.real_null_ray_here hs hn ht).bisectional

theorem Backward.SphereAt.null_ray [NeZero n] {p : M} (h : SphereAt J p)
    (hs : F.KappaSolution J κ) (hn : ¬ CompactSpace M) {t : ℝ} (ht : t ≤ 0) :
    ∃ x, BisectionalNullRay (F.S.metric t) J x := by
  exact ⟨p,h.null_ray_here hs hn ht⟩

/-- Each point on each time slice of a nonflat noncompact ancient complex
surface admits a minimizing ray with an orthogonal null bisectional direction. -/
theorem Backward.real_null_ray_at_of_noncompact_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) (hp : ¬ ∀ x, ComplexEuclidean F J x)
    {t : ℝ} (ht : t ≤ 0) (x : M) : RealNullRay (F.S.metric t) J x := by
  let : NeZero n := ⟨by omega⟩
  exact (spheres_of_noncompact_four hs hn hd hp x).real_null_ray_here hs hn ht

theorem Backward.null_ray_at_of_noncompact_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) (hp : ¬ ∀ x, ComplexEuclidean F J x)
    {t : ℝ} (ht : t ≤ 0) (x : M) : BisectionalNullRay (F.S.metric t) J x := by
  exact (real_null_ray_at_of_noncompact_four hs hn hd hp ht x).bisectional

/-- Each time slice of a nonflat noncompact ancient complex surface admits
a minimizing ray with an orthogonal null bisectional direction. -/
theorem Backward.null_ray_of_noncompact_four (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) (hp : ¬ ∀ x, ComplexEuclidean F J x)
    {t : ℝ} (ht : t ≤ 0) : ∃ x, BisectionalNullRay (F.S.metric t) J x := by
  exact ⟨_,null_ray_at_of_noncompact_four hs hn hd hp ht (Classical.arbitrary M)⟩

theorem Product.RicciFactor.spheres_and_null_rays (C : RicciFactor.{u} 4 κ)
    (hn : ¬ CompactSpace C.N) :
    (∀ x, SphereAt C.complex x) ∧
    ∀ t ≤ 0, ∀ x, BisectionalNullRay (C.flow.S.metric t) C.complex x := by
  have hp : ¬ ∀ x, ComplexEuclidean C.flow C.complex x :=
    fun he => C.nonflat (by decide) (Classical.arbitrary C.N) (he _)
  exact ⟨spheres_of_noncompact_four C.solution hn rfl hp,
    fun _ ht => null_ray_at_of_noncompact_four C.solution hn rfl hp ht⟩

variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [SecondCountableTopology M]

/-- Isolate what remains in real Ricci rank four on the actual factor
of the universal covering model. -/
theorem AncientFlow.KappaSolution.rank_four_obstruction (hs : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p ≤ 4) :
    Classification F J ∨
    ∃ (k : ℕ) (c : ℝ) (C : RicciFactor.{u} 4 c),
      n = 4 + 2*k ∧ c = κ / 4^k ∧
      (∀ s ≤ 0, ∀ x, ricciRank (F.S.metric s) x = 4) ∧
      Product.Models C k F.lifted (coverJ J) ∧
      ¬ CompactHermitianSymmetric C.flow C.complex ∧
      (CompactSpace C.N ∨
        (¬ CompactSpace C.N ∧ (∀ x, SphereAt C.complex x) ∧
          ∀ s ≤ 0, ∀ x, BisectionalNullRay (C.flow.S.metric s) C.complex x)) := by
  rcases hr.lt_or_eq with h | h
  · exact Or.inl (hs.theorem_3_3_of_rank_lt_four ht h)
  obtain ⟨d,k,c,C,he,_,hc,hd,hm⟩ := hs.cover_model
  have e : d = 4 := (hd t ht p).symm.trans h
  subst d
  by_cases hb : CompactHermitianSymmetric C.flow C.complex
  · let : CompactSpace C.N := hb.1
    obtain ⟨hsc,hdesc⟩ := hs.descend_compact_factor C hm
    exact Or.inl (Or.inr ⟨hsc,4,k,c,C,by decide,he,hb,hdesc⟩)
  refine Or.inr ⟨k,c,C,he,hc,hd,hm,hb,or_iff_not_imp_left.mpr ?_⟩
  exact fun hn => ⟨hn,C.spheres_and_null_rays hn⟩

end AncientKRF
end
