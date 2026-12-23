import FullKRF.RealFibration

/-! # Lemma 2.7 with one explicit lower radius for all real models -/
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

/-- This only depends on the dimension and the lower volume constant. -/
def chartScale (n : ℕ) (κ : ℝ) : ℝ := Atlas.lower (⌈groupBound n κ⌉₊ + 1)

theorem chartScale_bounds (n : ℕ) (κ : ℝ) : chartScale n κ ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨Atlas.lower_pos _,Atlas.lower_lt _⟩

attribute [local instance] RealPresentation.finite

namespace RealPresentation
omit [SigmaCompactSpace M] [T2Space M]
variable (P : RealPresentation G)

/-- The inverse image of the Euclidean stabilizer in the full deck group. -/
abbrev Λ (p : P.V) := Atlas.stabilizer P.baseAction p

/-- The chart uses the original Riemannian covering and the quotient distance
on the orbifold base. Both the large ball and its product with the compact
factor are divided by exactly the identifications of the stabilizer. -/
structure FundamentalChart (p : P.V) (r : ℝ) : Prop where
  positive : 0 < r
  separation : Atlas.Separated P.baseAction p r
  base_image : P.pr '' Metric.ball p (100*r) = Metric.ball (P.pr p) (100*r)
  base_distance : ∀ x ∈ Metric.ball p (100*r), ∀ y ∈ Metric.ball p (100*r),
    ∃ a : P.Λ p, dist (P.pr x) (P.pr y) = dist x (P.baseAction a.val y)
  total_open : IsOpen (P.chart p (100*r))
  total_image : P.projection '' (Prod.snd ⁻¹' Metric.ball p (100*r)) = P.chart p (100*r)
  stable : ∀ a : P.Λ p, ∀ z : P.N.total P.m, z.2 ∈ Metric.ball p (100*r) →
    (a.val • z).2 ∈ Metric.ball p (100*r)
  quotient : ∀ x y : P.N.total P.m, x.2 ∈ Metric.ball p (100*r) → y.2 ∈ Metric.ball p (100*r) →
    (P.projection x = P.projection y ↔ ∃ a : P.Λ p, a.val • y = x)

theorem fundamental {p : P.V} {r : ℝ} (hr : 0 < r) (hs : Atlas.Separated P.baseAction p r) :
    P.FundamentalChart p r := by
  refine ⟨hr,hs,Atlas.pr_ball _ _ _,fun _ hx _ hy => hs.distance hx hy,
    P.chart_open _ _,(P.chart_image _ _).symm,?_,?_⟩
  · intro a z hz
    rw [P.base_apply]
    exact Atlas.stabilizer_ball _ a hz
  intro x y hx hy
  rw [P.proj_eq]
  constructor
  · rintro ⟨a,rfl⟩
    rw [P.base_apply] at hx
    exact ⟨⟨a,hs.intersect hy hx⟩,rfl⟩
  rintro ⟨a,ha⟩
  exact ⟨a.val,ha⟩

theorem fiber_quotient (p : P.V) (x y : P.N.X) :
    P.projection (x,p) = P.projection (y,p) ↔
      ∃ a : P.Λ p, P.compactAction a.val y = x := by
  rw [P.proj_eq]
  constructor
  · rintro ⟨a,ha⟩
    have he : P.baseAction a p = p :=
      (P.base_apply a (y,p)).symm.trans (congrArg Prod.snd ha)
    rw [P.deck_apply] at ha
    exact ⟨⟨a,he⟩,congrArg Prod.fst ha⟩
  rintro ⟨a,ha⟩
  exact ⟨a.val,(P.deck_apply _ _).trans (Prod.ext ha a.property)⟩

end RealPresentation

/-- Lemma 2.7. The proof also works over a zero-dimensional base. -/
theorem lemma_2_7 [ConnectedSpace M] (h : InRealModuli G κ) (P : RealPresentation G)
    {R : ℝ} (hR : 0 < R) :
    ∃ (p : ℕ → P.V) (r : ℕ → ℝ),
      (∀ i, r i ∈ Set.Icc (chartScale n κ * R) R ∧ P.FundamentalChart (p i) (r i)) ∧
      (⋃ i, P.chart (p i) (r i)) = Set.univ := by
  have hk : Nat.card P.Γ ≤ ⌈groupBound n κ⌉₊ + 1 := by
    apply Nat.le_succ_of_le
    exact_mod_cast (eq_2_2 h P).trans (Nat.le_ceil _)
  obtain ⟨p,r,hs,hc⟩ := Atlas.countable_cover P.baseAction hk hR
  refine ⟨p,r,?_,?_⟩
  · intro i
    obtain ⟨hl,hu,he⟩ := hs i
    exact ⟨⟨hl,hu⟩,P.fundamental ((mul_pos (Atlas.lower_pos _) hR).trans_le hl) he⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z,rfl⟩ := P.surj x
  obtain ⟨i,hi⟩ := hc z.2
  exact mem_iUnion.mpr ⟨i,by rw [P.chart_image]; exact ⟨z,hi,rfl⟩⟩

end Paper
end AncientKRF
end
