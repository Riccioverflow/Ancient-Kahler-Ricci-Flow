/-
The coordinate symmetry argument adapts SourceCovariantPartial and
HarmonicMap.ConformalSource from DifferentialGeometry.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
-/
import KRFCover.Rotate
import DifferentialGeometry.Geometry.HarmonicMap.ConvexBarrier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # A holomorphic curve in a Kähler manifold has zero tension -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Sphere
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {u : ℂ → M}

/-- The Cauchy–Riemann equation for the two coordinate vectors. -/
structure Holomorphic (J : TangentJ I M) (u : ℂ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ,ℂ) I ∞ u
  cr : ∀ z, mfderiv 𝓘(ℝ,ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ,ℂ) I u z (1 : ℂ))

omit [T2Space M] in
theorem partial_symm (g : SmoothRiemannianMetric I M)
    (hu : ContMDiff 𝓘(ℝ,ℂ) I ∞ u) (z v w : ℂ) :
    planarCovDeriv g u z v w = planarCovDeriv g u z w v := by
  let X := (extChartAt I (u z)) ∘ u
  let s := u ⁻¹' (chartAt H (u z)).source
  have hs : IsOpen s := (chartAt H (u z)).open_source.preimage hu.continuous
  have hz : z ∈ s := mem_chart_source H (u z)
  have hX : ContDiffAt ℝ 2 X z :=
    ((contMDiffAt_extChartAt (I := I) (x := u z)).comp z
      (hu z)).contDiffAt.of_le (by decide)
  have hd := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let T := (trivializationAt E (TangentSpace I) (u z)).continuousLinearMapAt ℝ (u z)
  have hpair (a b : ℂ) : T (planarCovDeriv g u z a b) =
      fderiv ℝ (fderiv ℝ X) z a b +
        chartChristoffelContraction g (u z) (fderiv ℝ X z a) (fderiv ℝ X z b) (X z) := by
    have hh := chart_covDerivAlong_mfderiv_line g hs
      ((hu.of_le (by decide)).contMDiffOn) (a := u z) (fun _ ht => ht) hz a b
    dsimp only at hh
    erw [zero_smul,add_zero] at hh
    have he : fderiv ℝ (fun q => fderiv ℝ X q b) z a =
        fderiv ℝ (fderiv ℝ X) z a b := by
      rw [fderiv_clm_apply hd (differentiableAt_const b)]
      simp
    rw [← he]
    exact hh
  have hg : u z ∈ chartLeviCivitaGoodSet (I := I) (u z) := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact mem_extChartAt_source _
  have hinj : Function.Injective T := Function.LeftInverse.injective
    (g := trivFromE I (u z) (u z)) (Parallel.from_to hg)
  apply hinj
  rw [hpair,hpair,(hX.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq v w,
    chartChristoffelContraction_symm g (u z) (fderiv ℝ X z v) (fderiv ℝ X z w)]

theorem Holomorphic.rotate (hu : Holomorphic J u) (hk : IsKahler g J) (z v : ℂ) :
    planarCovDeriv g u z v Complex.I = J (u z) (planarCovDeriv g u z v 1) := by
  let c := fun t : ℝ => u (z + t • v)
  let Y : ∀ t, TangentSpace I (c t) := fun t => mfderiv 𝓘(ℝ,ℂ) I u (z + t • v) (1 : ℂ)
  have hl : ContDiffAt ℝ ∞ (fun t : ℝ => z + t • v) 0 := by fun_prop
  have hl' : ContMDiffAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℂ)).tangent ∞
      (fun t : ℝ => (⟨z + t • v,(1 : ℂ)⟩ : TangentBundle 𝓘(ℝ,ℂ) ℂ)) 0 := by
    have hp : ContDiffAt ℝ ∞ (fun t : ℝ => (z + t • v,(1 : ℂ))) 0 :=
      hl.prodMk contDiffAt_const
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,ℂ))).contMDiffAt.comp 0
      hp.contMDiffAt
  have hY : ContMDiffAt 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (⟨c t,Y t⟩ : TangentBundle I M)) 0 :=
    (hu.smooth.contMDiff_tangentMap (by simp)).contMDiffAt.comp 0 hl'
  have he := (Cover.rotate_along hk Y 0 hY).2
  have he' : (fun t => J (c t) (Y t)) =
      (fun t : ℝ => mfderiv 𝓘(ℝ,ℂ) I u (z + t • v) Complex.I) :=
    funext fun t => (hu.cr _).symm
  rw [he'] at he
  dsimp only [c,Y] at he
  erw [zero_smul,add_zero] at he
  exact he

theorem Holomorphic.harmonic (hu : Holomorphic J u) (hk : IsKahler g J) (z : ℂ) :
    planarTension g u z = 0 := by
  rw [planarTension,hu.rotate hk,partial_symm g hu.smooth z Complex.I 1,
    hu.rotate hk,hk.square,add_neg_cancel]

end AncientKRF.Sphere
end
