/-
Adapted from DifferentialGeometry.Geometry.Comparison.Variation.LocalSecondVariation
and DifferentialGeometry.Geometry.Geodesic.SyngeReturnDeterminant.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Only the curvature of the plane spanned by the velocity and its rotation
is used. The return field is explicit, with no orientation hypothesis.
-/
import KRFCover.Rotate
import DifferentialGeometry.Geometry.Geodesic.SyngeReturnDeterminant

/-! # Fixed points of holomorphic isometries by a twisted geodesic variation -/

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace AncientKRF.Cover
open Parallel
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Curvature

/-- Strict positivity on the complex line spanned by every nonzero tangent vector. -/
def PositiveHolomorphic (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Prop :=
  ∀ (p : M) (v : TangentSpace I p), v ≠ 0 →
    0 < g.inner p (riemannOp (leviCivitaConnection g) p (J p v) v v) (J p v)

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M]

private theorem negative_variation
    (g : SmoothRiemannianMetric I M)
    (F : M ≃ₘ⟮I, I⟯ M)
    (hF : ∀ p (v w : TangentSpace I p),
      g.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = g.inner p v w)
    (γ : ℝ → M) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hg : IsGeodesicOn (I := I) g γ (Icc 0 L)) (htw : γ L = F (γ 0))
    (W : ∀ t, TangentSpace I (γ t))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, W t⟩ : TangentBundle I M)) (Ioo (-δ) (L + δ)))
    (hpar : ∀ t ∈ Icc (0 : ℝ) L, covDerivAlong (I := I) g γ W t = 0)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) L, 0 < g.inner (γ t)
      (riemannOp (leviCivitaConnection g) (γ t) (W t)
        (mfderiv 𝓘(ℝ,ℝ) I γ t 1) (mfderiv 𝓘(ℝ,ℝ) I γ t 1)) (W t))
    (hWL : (W L : E) = (mfderiv I I F (γ 0) (W 0) : E)) :
    ∃ f : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (univ ×ˢ Ioo (-δ) (L + δ)) ∧
      (fun t => f (0, t)) = γ ∧ (∀ s, f (s, L) = F (f (s, 0))) ∧
      deriv (deriv (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L)) 0 < 0 := by
  obtain ⟨f, hf, hc, ht, hv, hrad⟩ :=
    exists_twisted_variation_of_field g F hF γ W isOpen_Ioo hW L htw hWL
  have hc' : (fun t => f (0, t)) = γ := funext hc
  refine ⟨f, hf, hc', ht, ?_⟩
  have hparf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      covDerivAlong (I := I) g (fun u => f (0, u))
        (centralVariationField (I := I) (Function.curry f)) t = 0 := by
    have hh := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve g (t := t)
      (centralVariationField (I := I) (Function.curry f)) W
      (Filter.Eventually.of_forall hc) (Filter.Eventually.of_forall hv)
    exact hh.trans (hpar t ht)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      0 < centralCurvatureDensity (I := I) g (Function.curry f) t := by
    unfold centralCurvatureDensity centralVariationField centralVelocity
    dsimp only [Function.curry]
    erw [hc', hc, hv]
    exact hcurv t ht
  apply secondVariation_curveEnergy_neg_of_parallel_geodesicEndpoints_local g f hL
    (isOpen_univ.prod isOpen_Ioo) (fun p hp => ⟨mem_univ _, ?_⟩) hf
    (by rw [hc']; exact hg) ((hrad 0).isGeodesicOn univ 0 (mem_univ _))
    ((hrad L).isGeodesicOn univ 0 (mem_univ _)) hparf hpos
  constructor <;> linarith [hp.2.1, hp.2.2]


variable [ConnectedSpace M]

/-- A holomorphic isometry on a compact Kähler manifold of positive
holomorphic sectional curvature has a fixed point. -/
theorem fixed_point (hk : IsKahler g J) (hpos : PositiveHolomorphic g J)
    (F : M ≃ₘ⟮I,I⟯ M)
    (hF : ∀ p (v w : TangentSpace I p),
      g.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = g.inner p v w)
    (hJ : ∀ p (v : TangentSpace I p),
      mfderiv I I F p (J p v) = J (F p) (mfderiv I I F p v)) :
    ∃ p, F p = p := by
  by_contra! hfree
  obtain ⟨L,γ,hL,hγ,hg,htw,hspeed,hE,hmin,_,hmatch⟩ :=
    exists_minimal_twisted_geodesic_with_endpoint_tangent g F hF hfree
  let V := fun t => mfderiv 𝓘(ℝ,ℝ) I γ t 1
  let W := fun t => J (γ t) (V t)
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  have hv (t : ℝ) : ContMDiffAt 𝓘(ℝ,ℝ) I.tangent ∞
      (fun s => (⟨γ s,V s⟩ : TangentBundle I M)) t :=
    hγ.contMDiffAt.velocityLift (by simp)
  have hw : ContMDiff 𝓘(ℝ,ℝ) I.tangent ∞
      (fun s => (⟨γ s,W s⟩ : TangentBundle I M)) := fun t => (rotate_along hk V t (hv t)).1
  have hparallel (t : ℝ) : covDerivAlong g γ W t = 0 := by
    have he : covDerivAlong g γ V t = 0 :=
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ t
        (hγ.contMDiffAt.of_le (by decide)) (hg t)
    exact (rotate_along hk V t (hv t)).2.trans (by rw [he,map_zero])
  have hWL : (W L : E) = (mfderiv I I F (γ 0) (W 0) : E) := by
    have he : (V L : E) = (mfderiv I I F (γ 0) (V 0) : E) := hmatch.symm
    let A : M → E →ₗ[ℝ] E := fun x => J x
    change A (γ L) (V L) = mfderiv I I F (γ 0) (J (γ 0) (V 0))
    rw [hJ]
    exact congrArg₂ (fun x v => A x v) htw he
  have hn (t : ℝ) : V t ≠ 0 := by
    intro hz
    have he : g.inner (γ t) (V t) (V t) = 1 := hspeed t
    rw [hz,map_zero] at he
    exact zero_ne_one he
  obtain ⟨f,hf,hc,ht,hneg⟩ := negative_variation g F hF γ hL zero_lt_one
    (hg.isGeodesicOn _) htw W hw.contMDiffOn (fun t _ => hparallel t)
    (fun t _ => hpos (γ t) (V t) (hn t)) hWL
  have hcc : Icc (0 : ℝ) L ⊆ Ioo (-(1:ℝ)) (L + (1:ℝ)) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hstrip : (Ioo (-1 : ℝ) 1 ×ˢ Icc 0 L) ⊆ (univ ×ˢ Ioo (-(1:ℝ)) (L + (1:ℝ))) :=
    fun _ hp => ⟨mem_univ _, hcc hp.2⟩
  have hlocal : IsLocalMin (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L) 0 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with s hs
    change curveEnergy (I := I) g (fun t => f (0, t)) 0 L ≤ _
    rw [hc, hE]
    exact hmin _ (Comparison.smoothNearInterval_slice (isOpen_univ.prod isOpen_Ioo) hstrip hf hs) (ht s)
  have hsmooth := curveEnergy_contDiffOn_of_smooth_near_strip g f hL.le
    (isOpen_univ.prod isOpen_Ioo) hstrip hf
  have hcont := hsmooth.continuousOn.continuousAt
    (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  exact (not_lt_of_ge (DifferentialGeometry.Analysis.second_deriv_nonneg_of_isLocalMin hlocal hcont)) hneg

end AncientKRF.Cover
end
