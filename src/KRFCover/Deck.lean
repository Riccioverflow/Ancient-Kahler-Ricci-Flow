import KRFCover.Finite
import KRFReduction.Cover
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometry
import DifferentialGeometry.Geometry.Metric.Pullback.Product

/-! # Transporting the deck action to an arbitrary holomorphic isometric model -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

/-- A finite order deck action, transported to a model, preserves the model
metric and the given lift of the base complex structure. -/
theorem deck_on_model (h : F.KappaSolution J κ)
    (e : X ≃ₘ⟮I,𝓡 n⟯ UniversalCover M)
    (A : ∀ x : X, TangentSpace I x → TangentSpace I x)
    (hJ : ∀ x v, mfderiv I (𝓡 n) e x (A x v) =
      coverJ J (e x) (mfderiv I (𝓡 n) e x v))
    (a : FundamentalGroup M (default : M)) :
    ∃ (Φ : X ≃ₘ⟮I,I⟯ X) (d : ℕ), 0 < d ∧ (∀ x, Φ^[d] x = x) ∧
      (∀ x, e (Φ x) = a • e x) ∧
      (∀ x v, mfderiv I I Φ x (A x v) = A (Φ x) (mfderiv I I Φ x v)) ∧
      ∀ t, pullbackMetricCross (pullbackMetricCross (liftedMetric (F.S.metric t)) e) Φ =
        pullbackMetricCross (liftedMetric (F.S.metric t)) e := by
  let Φ := (e.trans (deckDiffeo (I := 𝓡 n) a)).trans e.symm
  have he (x : X) : e (Φ x) = a • e x := e.apply_symm_apply _
  have hp (i : ℕ) (x : X) : e (Φ^[i] x) = a^i • e x := by
    induction i with
    | zero => rw [iterate_zero_apply,pow_zero,one_smul]
    | succ i ih => rw [iterate_succ_apply',he,ih,pow_succ',mul_smul]
  obtain ⟨d,hd,ha⟩ := h.deck_finite_order a
  refine ⟨Φ,d,hd,fun x => e.injective ((hp d x).trans (by rw [ha,one_smul]; rfl)),he,?_⟩
  let D := mfderiv I (𝓡 n) e
  let B := mfderiv I I Φ
  have hb (x : X) : proj (e (Φ x)) = proj (e x) := by rw [he,proj_deckAct]
  have hdB (x : X) (v : TangentSpace I x) : D (Φ x) (B x v) = D x v := by
    have hc : (e : X → UniversalCover M) ∘ Φ =
        (fun q : UniversalCover M => a • q) ∘ e := funext he
    have eq := congrArg (fun f : X → UniversalCover M =>
      (mfderiv I (𝓡 n) f x v : EuclideanSpace ℝ (Fin n))) hc
    rw [mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide))
      (Φ.contMDiff.mdifferentiableAt (by decide)), mfderiv_comp_apply x
      ((deckAct_contMDiff (I := 𝓡 n) a).mdifferentiableAt (by decide))
      (e.contMDiff.mdifferentiableAt (by decide)), (hasMFDerivAt_deck (I := 𝓡 n) a (e x)).mfderiv] at eq
    exact eq
  constructor
  · intro x v
    have hinj : Injective (D (Φ x)) :=
      (e.mfderivToContinuousLinearEquiv (by decide) (Φ x)).injective
    apply hinj
    change D (Φ x) (B x (A x v)) = D (Φ x) (A (Φ x) (B x v))
    rw [hdB]
    change mfderiv I (𝓡 n) e x (A x v) = mfderiv I (𝓡 n) e (Φ x) (A (Φ x) (B x v))
    rw [hJ,hJ]
    change J (proj (e x)) (D x v) = J (proj (e (Φ x))) (D (Φ x) (B x v))
    rw [hdB,hb]
  · intro t
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,pullbackMetricCross_inner,pullbackMetricCross_inner]
    change (F.S.metric t).inner (proj (e (Φ x))) (D (Φ x) (B x v)) (D (Φ x) (B x w)) =
      (F.S.metric t).inner (proj (e x)) (D x v) (D x w)
    rw [hdB,hdB,hb]

omit [T2Space M] [SigmaCompactSpace M] in
/-- For a trivial deck action the same map composed with projection
descends all the metrics at once. -/
theorem project_model (ht : ∀ a : FundamentalGroup M (default : M), a = 1)
    (e : X ≃ₘ⟮I,𝓡 n⟯ UniversalCover M)
    (A : ∀ x : X, TangentSpace I x → TangentSpace I x)
    (hJ : ∀ x v, mfderiv I (𝓡 n) e x (A x v) =
      coverJ J (e x) (mfderiv I (𝓡 n) e x v)) :
    SimplyConnectedSpace M ∧ ∃ f : X ≃ₘ⟮I,𝓡 n⟯ M,
      (∀ x, f x = proj (e x)) ∧
      (∀ x v, mfderiv I (𝓡 n) f x (A x v) = J (f x) (mfderiv I (𝓡 n) f x v)) ∧
      ∀ g, pullbackMetricCross g f = pullbackMetricCross (liftedMetric g) e := by
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hb : Bijective (proj : UniversalCover M → M) := by
    refine ⟨?_, DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected⟩
    intro x y hxy
    obtain ⟨a,ha⟩ := (proj_eq_iff_smul x y).mp hxy
    rwa [ht a,one_smul] at ha
  let P := (proj_localDiffeo (I := 𝓡 n)).diffeomorphOfBijective hb
  let f := e.trans P
  refine ⟨P.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace,f,fun _ => rfl,?_⟩
  have hd (x : X) (v : TangentSpace I x) :
      mfderiv I (𝓡 n) f x v = mfderiv I (𝓡 n) e x v := by
    have hh := mfderiv_comp_apply x
      ((proj_contMDiff (I := 𝓡 n) (M := M)).mdifferentiableAt (by decide))
      (e.contMDiff.mdifferentiableAt (by decide)) v
    rw [(proj_hasMFDerivAt_id (I := 𝓡 n) (e x)).mfderiv] at hh
    exact hh
  constructor
  · intro x v
    rw [hd,hd]
    exact hJ x v
  · intro g
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,pullbackMetricCross_inner,hd,hd]
    rfl

end AncientKRF.Cover
end
