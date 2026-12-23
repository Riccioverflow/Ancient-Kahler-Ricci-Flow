import FullKRF.ModelIsometry
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # An extra real coordinate in Euclidean space -/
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
local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem split_E (m : ℕ) :
    ∃ L : 𝔼 (m+1) ≃L[ℝ] 𝔼 m × ℝ,
      (∀ v w, inner ℝ v w = inner ℝ (L v).1 (L w).1 + inner ℝ (L v).2 (L w).2) ∧
      ∀ v, ‖v‖ ^ 2 = ‖(L v).1‖ ^ 2 + (L v).2 ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).prod (OrthonormalBasis.singleton (Fin 1) ℝ)
  let e : 𝔼 (m+1) ≃ₗᵢ[ℝ] WithLp 2 (𝔼 m × ℝ) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans b.repr.symm
  refine ⟨e.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _),
    fun v w => (e.inner_map_map v w).symm,?_⟩
  intro v
  have hs := WithLp.prod_norm_sq_eq_of_L2 (e v)
  rw [e.norm_map,Real.norm_eq_abs,sq_abs] at hs
  exact hs

omit [SigmaCompactSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
theorem split_chart_deriv {m : ℕ} (L : 𝔼 (m+1) ≃L[ℝ] 𝔼 m × ℝ)
    (x : M × 𝔼 (m+1)) (v : TangentSpace ((𝓡 n).prod (𝓡 (m+1))) x) :
    mfderiv ((𝓡 n).prod (𝓡 (m+1))) (((𝓡 n).prod (𝓡 m)).prod 𝓘(ℝ,ℝ))
      (fun p : M × 𝔼 (m+1) => ((p.1,(L p.2).1),(L p.2).2)) x v =
      ((v.1,(L v.2).1),(L v.2).2) := by
  let a : 𝔼 (m+1) →L[ℝ] 𝔼 m :=
    (ContinuousLinearMap.fst ℝ (𝔼 m) ℝ).comp L.toContinuousLinearMap
  let b : 𝔼 (m+1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (𝔼 m) ℝ).comp L.toContinuousLinearMap
  let I := (𝓡 n).prod (𝓡 (m+1))
  have ha : MDifferentiableAt (𝓡 (m+1)) (𝓡 m) a x.2 := a.differentiable.mdifferentiable _
  have hb : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) b x.2 := b.differentiable.mdifferentiable _
  have hf : MDifferentiableAt I (𝓡 n) Prod.fst x := mdifferentiableAt_fst
  have hs : MDifferentiableAt I (𝓡 (m+1)) Prod.snd x := mdifferentiableAt_snd
  have hac := ha.comp x hs
  have hbc := hb.comp x hs
  change mfderiv I _ (fun p => ((p.1,(a ∘ Prod.snd) p),(b ∘ Prod.snd) p)) x v = _
  rw [mfderiv_prodMk (hf.prodMk hac) hbc,mfderiv_prodMk hf hac,
    mfderiv_comp x ha hs,mfderiv_comp x hb hs,mfderiv_eq_fderiv,mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv,mfderiv_fst,mfderiv_snd]
  rfl

omit [SigmaCompactSpace M] in
theorem join_E (g : SmoothRiemannianMetric (𝓡 n) M) (m : ℕ) :
    ∃ d : (M × 𝔼 (m+1)) ≃ₘ⟮(𝓡 n).prod (𝓡 (m+1)),((𝓡 n).prod (𝓡 m)).prod 𝓘(ℝ,ℝ)⟯
        ((M × 𝔼 m) × ℝ),
      pullbackMetricCross ((g.prod (euclideanMetric (E := 𝔼 m))).prod euclideanMetric) d =
        g.prod euclideanMetric ∧
      ∀ p, (d p).1.1 = p.1 ∧ ‖p.2‖ ^ 2 = ‖(d p).1.2‖ ^ 2 + (d p).2 ^ 2 := by
  obtain ⟨L,hi,hn⟩ := split_E m
  let d : (M × 𝔼 (m+1)) ≃ₘ⟮(𝓡 n).prod (𝓡 (m+1)),((𝓡 n).prod (𝓡 m)).prod 𝓘(ℝ,ℝ)⟯
      ((M × 𝔼 m) × ℝ) := {
    toEquiv := ((Equiv.refl M).prodCongr L.toEquiv).trans (Equiv.prodAssoc M (𝔼 m) ℝ).symm
    contMDiff_toFun := by
      let a := (ContinuousLinearMap.fst ℝ (𝔼 m) ℝ).comp L.toContinuousLinearMap
      let b := (ContinuousLinearMap.snd ℝ (𝔼 m) ℝ).comp L.toContinuousLinearMap
      exact (contMDiff_fst.prodMk (a.contMDiff.comp contMDiff_snd)).prodMk
        (b.contMDiff.comp contMDiff_snd)
    contMDiff_invFun := by
      have hL : ContMDiff ((𝓡 m).prod 𝓘(ℝ,ℝ)) (𝓡 (m+1)) ∞ L.symm :=
        by
          have hD : ContMDiff ((𝓡 m).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,𝔼 m × ℝ) ∞
              (id : 𝔼 m × ℝ → 𝔼 m × ℝ) := by
            rw [contMDiff_prod_module_iff,← contMDiff_prod_iff]
            exact contMDiff_id
          exact L.symm.contDiff.contMDiff.comp hD
      exact (contMDiff_fst.comp contMDiff_fst).prodMk
        (hL.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)) }
  refine ⟨d,?_,fun p => ⟨rfl,hn p.2⟩⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hd (z : TangentSpace ((𝓡 n).prod (𝓡 (m+1))) x) :
      mfderiv ((𝓡 n).prod (𝓡 (m+1))) (((𝓡 n).prod (𝓡 m)).prod 𝓘(ℝ,ℝ)) d x z =
        ((z.1,(L z.2).1),(L z.2).2) := split_chart_deriv L x z
  rw [pullbackMetricCross_inner,hd,hd,SmoothRiemannianMetric.prod_inner,
    SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner,
    euclideanMetric_inner,euclideanMetric_inner,euclideanMetric_inner]
  change g.inner x.1 v.1 w.1 + inner ℝ (L v.2).1 (L w.2).1 + inner ℝ (L v.2).2 (L w.2).2 =
    g.inner x.1 v.1 w.1 + inner ℝ v.2 w.2
  rw [hi,add_assoc]

end Paper
end AncientKRF
end
