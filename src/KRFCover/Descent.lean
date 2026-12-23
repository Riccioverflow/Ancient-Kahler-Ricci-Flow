import KRFCover.Product
import KRFCover.Deck

/-! # Removing the universal cover in the classification of ancient κ-solutions -/
noncomputable section
open Bundle Manifold Function
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF.Cover
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

open Whole
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [ConnectedSpace N] [BoundarylessManifold I N] {U : TangentJ I N}
  {m : ℕ}

/-- The complex structure of the model, acting on a vector at x. -/
def modelRotation (U : TangentJ I N) (m : ℕ) (x : N × CSpace m)
    (v : TangentSpace (I.prod 𝓘(ℝ,CSpace m)) x) : TangentSpace (I.prod 𝓘(ℝ,CSpace m)) x :=
  (U x.1 v.1, Complex.I • v.2)

/-- If the cover has the product model at a single time, no deck transformation
other than the identity is possible. No condition on curvature operators
of the original solution or prior restriction on its fundamental group. -/
theorem deck_trivial_at (h : F.KappaSolution J κ) (τ : ℝ) {g : SmoothRiemannianMetric I N}
    (hk : IsKahler g U) (hc : PositiveHolomorphic g U)
    (hr : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor g x v v)
    (e : (N × CSpace m) ≃ₘ⟮I.prod 𝓘(ℝ,CSpace m),𝓡 n⟯ UniversalCover M)
    (hi : pullbackMetricCross (liftedMetric (F.S.metric τ)) e =
      g.prod (euclideanMetric (E := CSpace m)))
    (hj : ∀ x v, mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x (modelRotation U m x v) =
      coverJ J (e x) (mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x v))
    (a : FundamentalGroup M (default : M)) : a = 1 := by
  obtain ⟨Φ,d,hd,hp,he,hJ,hg⟩ := deck_on_model h e (modelRotation U m) hj a
  have hi' := hg τ
  rw [hi] at hi'
  have hf : ∃ x, Φ x = x := by
    refine fixed_on_product_of_positive hk hc hr hi' ?_ hd hp
    intro x v
    have eq := hJ x (v,0)
    change mfderiv _ _ Φ x (U x.1 v,Complex.I • (0 : CSpace m)) = _ at eq
    rw [smul_zero] at eq
    exact congrArg Prod.fst eq
  obtain ⟨x,hx⟩ := hf
  exact (deckAct_eq_self_iff (e x)).mp ((he x).symm.trans (congrArg e hx))

/-- Descent for an all-time splitting. The same diffeomorphism, given by
projection after e, works for the whole interval. -/
theorem descend_at (h : F.KappaSolution J κ) {τ : ℝ} (hτ : τ ≤ 0) {g : ℝ → SmoothRiemannianMetric I N}
    (hk : IsKahler (g τ) U) (hc : PositiveHolomorphic (g τ) U)
    (hr : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor (g τ) x v v)
    (e : (N × CSpace m) ≃ₘ⟮I.prod 𝓘(ℝ,CSpace m),𝓡 n⟯ UniversalCover M)
    (hi : ∀ t, t ≤ 0 → pullbackMetricCross (liftedMetric (F.S.metric t)) e =
      (g t).prod (euclideanMetric (E := CSpace m)))
    (hj : ∀ x v, mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x (modelRotation U m x v) =
      coverJ J (e x) (mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x v)) :
    SimplyConnectedSpace M ∧
    ∃ f : (N × CSpace m) ≃ₘ⟮I.prod 𝓘(ℝ,CSpace m),𝓡 n⟯ M,
      (∀ x, f x = proj (e x)) ∧
      (∀ x v, mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) f x (modelRotation U m x v) =
        J (f x) (mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) f x v)) ∧
      ∀ t, t ≤ 0 → pullbackMetricCross (F.S.metric t) f =
        (g t).prod (euclideanMetric (E := CSpace m)) := by
  have ht := deck_trivial_at h τ hk hc hr e (hi τ hτ) hj
  obtain ⟨hs,f,hf,hj',hg⟩ := project_model ht e (modelRotation U m) hj
  exact ⟨hs,f,hf,hj',fun t h₀ => (hg _).trans (hi t h₀)⟩

theorem deck_trivial (h : F.KappaSolution J κ) {g : SmoothRiemannianMetric I N}
    (hk : IsKahler g U) (hc : NonnegativeOperator g)
    (hr : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor g x v v)
    (e : (N × CSpace m) ≃ₘ⟮I.prod 𝓘(ℝ,CSpace m),𝓡 n⟯ UniversalCover M)
    (hi : pullbackMetricCross (liftedMetric (F.S.metric 0)) e =
      g.prod (euclideanMetric (E := CSpace m)))
    (hj : ∀ x v, mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x (modelRotation U m x v) =
      coverJ J (e x) (mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x v))
    (a : FundamentalGroup M (default : M)) : a = 1 :=
  deck_trivial_at h 0 hk (positive_holomorphic hk hc hr) hr e hi hj a

theorem descend (h : F.KappaSolution J κ) {g : ℝ → SmoothRiemannianMetric I N}
    (hk : IsKahler (g 0) U) (hc : NonnegativeOperator (g 0))
    (hr : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor (g 0) x v v)
    (e : (N × CSpace m) ≃ₘ⟮I.prod 𝓘(ℝ,CSpace m),𝓡 n⟯ UniversalCover M)
    (hi : ∀ t, t ≤ 0 → pullbackMetricCross (liftedMetric (F.S.metric t)) e =
      (g t).prod (euclideanMetric (E := CSpace m)))
    (hj : ∀ x v, mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x (modelRotation U m x v) =
      coverJ J (e x) (mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) e x v)) :
    SimplyConnectedSpace M ∧
    ∃ f : (N × CSpace m) ≃ₘ⟮I.prod 𝓘(ℝ,CSpace m),𝓡 n⟯ M,
      (∀ x, f x = proj (e x)) ∧
      (∀ x v, mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) f x (modelRotation U m x v) =
        J (f x) (mfderiv (I.prod 𝓘(ℝ,CSpace m)) (𝓡 n) f x v)) ∧
      ∀ t, t ≤ 0 → pullbackMetricCross (F.S.metric t) f =
        (g t).prod (euclideanMetric (E := CSpace m)) :=
  descend_at h le_rfl hk (positive_holomorphic hk hc hr) hr e hi hj

end AncientKRF.Cover
end
