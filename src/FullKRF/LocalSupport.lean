/-
Adapted from Geometry/Flow/RicciFlow/Estimates/Distance/UpperSupport.lean.
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
Use a compact-ball minimizer on the relevant segment, with the Ricci
estimate needed only near its ends. No global geodesic extension is used.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/
import FullKRF.LocalSegment

noncomputable section

universe u uE uH

open DifferentialGeometry DifferentialGeometry.RicciFlow
namespace AncientKRF.Paper

open _root_.Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Convexity
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped _root_.Manifold ContDiff _root_.Topology _root_.Bundle ENNReal

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Geometry.Comparison.Variation.Curve

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem compact_upper_support
    [PreconnectedSpace M]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {T tau K r : Real}
    (ht : T - tau ∈ D.regular)
    (hr : 0 < r)
    (x y : M)
    (hc : IsCompact (riemannianClosedBallOf (S.metric (T - tau)) x 1))
    (hd : (riemannianEDistOf (S.metric (T - tau)) x y).toReal < 1)
    (hlong :
      2 * r ≤
        (riemannianEDistOf
          (I := I) (S.metric (T - tau)) x y).toReal)
    (hRic : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf
          (I := I) (S.metric (T - tau)) x z < ENNReal.ofReal r ∨
        riemannianEDistOf
          (I := I) (S.metric (T - tau)) y z < ENNReal.ofReal r) →
      ricciTensor (I := I) (S.metric (T - tau)) z w w ≤
        ((Module.finrank Real E : Real) - 1) * K *
          (S.metric (T - tau)).inner z w w) :
    ∃ phi : Real → Real, ∃ d : Real,
      phi tau =
          (riemannianEDistOf
            (I := I) (S.metric (T - tau)) x y).toReal ∧
      (fun s ↦
          (riemannianEDistOf
            (I := I) (S.metric (T - s)) x y).toReal) ≤ᶠ[𝓝[>] tau] phi ∧
      HasDerivAt phi d tau ∧
      d ≤ 2 * ((Module.finrank Real E : Real) - 1) *
        ((2 / 3 : Real) * K * r + 1 / r) := by
  classical
  let : Nonempty M := ⟨x⟩
  let : ConnectedSpace M := ⟨inferInstance⟩
  let g := S.metric (T - tau)
  let ell := (riemannianEDistOf g x y).toReal
  have hell_long : 2 * r ≤ ell := hlong
  have hell_pos : 0 < ell := by linarith
  obtain ⟨gamma,hgamma0,hgammaL,hgamma,hgeo,hunit⟩ :=
    compact_unit_segment g hc rfl hell_pos hd
  have hgammaOne : ContMDiff 𝓘(Real, Real) I 1 gamma := hgamma.of_le (by decide)
  have hvel : ∀ t ∈ Icc (0 : Real) ell,
      mfderiv 𝓘(Real, Real) I gamma t 1 ≠ 0 := by
    intro t _ht hzero
    have hone := hunit t _ht
    rw [hzero] at hone
    have h01 : (0 : Real) = 1 := by
      simpa only [map_zero] using hone
    exact zero_ne_one h01
  have hpath : arcLength g gamma 0 ell = ell := by
    rw [unit_arc g gamma hunit le_rfl hell_pos.le le_rfl,sub_zero]
  have hseg (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ell) :
      riemannianEDistOf g (gamma a) (gamma b) ≤ ENNReal.ofReal (b-a) := by
    rw [← unit_arc g gamma hunit ha hab hb]
    exact riemannianEDistOf_le_arcLength g hab hgammaOne.contMDiffOn
  have hmin : ∀ eta : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 eta (Icc 0 ell) →
      eta 0 = gamma 0 → eta ell = gamma ell →
      DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g gamma 0 ell ≤
        DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g eta 0 ell := by
    intro eta heta heta0 hetaL
    have heta_nonneg : 0 ≤ DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength (I := I) g eta 0 ell := by
      unfold DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength
      exact intervalIntegral.integral_nonneg hell_pos.le
        (fun _ _ ↦ Real.sqrt_nonneg _)
    have hed := riemannianEDistOf_le_arcLength g hell_pos.le heta
    rw [heta0,hetaL,hgamma0,hgammaL] at hed
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rw [ENNReal.toReal_ofReal heta_nonneg] at hreal
    rw [hpath]
    exact hreal
  let A : Real := ((Module.finrank Real E : Real) - 1) * K
  have hRicGamma : ∀ t ∈ Icc (0 : Real) ell,
      t < r ∨ ell - r < t →
      ricciTensor (I := I) g (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t 1)
          (mfderiv 𝓘(Real, Real) I gamma t 1) ≤ A := by
    intro t ht hend
    have hball :
        riemannianEDistOf (I := I) g x (gamma t) < ENNReal.ofReal r ∨
          riemannianEDistOf (I := I) g y (gamma t) < ENNReal.ofReal r := by
      rcases hend with hleft | hright
      · left
        have hh := hseg 0 t le_rfl ht.1 ht.2
        rw [hgamma0,sub_zero] at hh
        exact hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hleft)
      · right
        have hh := hseg t ell ht.1 ht.2 le_rfl
        rw [hgammaL,riemannianEDistOf_comm] at hh
        exact hh.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith))
    have hraw :=
      hRic (gamma t) (mfderiv 𝓘(Real, Real) I gamma t 1)
        (by simpa only [g] using hball)
    have hu := hunit t ht
    simpa only [g, A, hu, mul_one] using hraw
  let R : Real → Real := fun t ↦
    ricciTensor (I := I) g (gamma t)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
      (mfderiv 𝓘(Real, Real) I gamma t 1)
  have hRicInt :
      (∫ t in (0 : Real)..ell, R t) ≤
        (Module.finrank Real E - 1 : Real) * (2 / r) +
          A * (4 * r / 3) := by
    simpa only [R] using
      DifferentialGeometry.Geometry.Comparison.Variation.integral_ricciTensor_le_of_endpoint_bound
        (I := I) g gamma
        (L := ell) (r := r) (A := A)
        hr hell_long hgamma hgeo hunit hmin hRicGamma
  let phi : Real → Real := fun s ↦
    DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength
      (I := I) (S.metric (T - s)) gamma 0 ell
  have hcontact : phi tau = ell := by
    simpa only [phi, g] using hpath
  have hupper :
      (fun s ↦
        (riemannianEDistOf
          (I := I) (S.metric (T - s)) x y).toReal) ≤ᶠ[𝓝[>] tau] phi := by
    exact Filter.Eventually.of_forall (fun s ↦ by
      have hed := riemannianEDistOf_le_arcLength
        (I := I) (S.metric (T - s))
        hell_pos.le hgammaOne.contMDiffOn
      rw [hgamma0, hgammaL] at hed
      have hphi_nonneg : 0 ≤ phi s := by
        dsimp only [phi, DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength]
        exact intervalIntegral.integral_nonneg hell_pos.le
          (fun _ _ ↦ Real.sqrt_nonneg _)
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rw [ENNReal.toReal_ofReal hphi_nonneg] at hreal
      exact hreal)
  have hforward :
      HasDerivAt
        (fun s ↦ DifferentialGeometry.Geometry.Comparison.Variation.Curve.arcLength
          (I := I) (S.metric s) gamma 0 ell)
        (-(∫ t in (0 : Real)..ell, R t)) (T - tau) := by
    have h := pathLength_timeDeriv_of_ricciFlow
      (I := I) S hS hell_pos.le ht gamma hgammaOne hvel
    have hint :
        (∫ u in (0 : Real)..ell,
          -ricciTensor (I := I) (S.metric (T - tau)) (gamma u)
              (mfderiv 𝓘(Real, Real) I gamma u 1)
              (mfderiv 𝓘(Real, Real) I gamma u 1) /
            Real.sqrt ((S.metric (T - tau)).inner (gamma u)
              (mfderiv 𝓘(Real, Real) I gamma u 1)
              (mfderiv 𝓘(Real, Real) I gamma u 1))) =
          -(∫ u in (0 : Real)..ell, R u) := by
      calc
        _ = ∫ u in (0 : Real)..ell, -R u := by
          apply intervalIntegral.integral_congr
          intro u _hu
          change
            -ricciTensor (I := I) (S.metric (T - tau)) (gamma u)
                (mfderiv 𝓘(Real, Real) I gamma u 1)
                (mfderiv 𝓘(Real, Real) I gamma u 1) /
              Real.sqrt ((S.metric (T - tau)).inner (gamma u)
                (mfderiv 𝓘(Real, Real) I gamma u 1)
                (mfderiv 𝓘(Real, Real) I gamma u 1)) =
              -R u
          rw [uIcc_of_le hell_pos.le] at _hu
          have hu := hunit u _hu
          rw [show
            (S.metric (T - tau)).inner (gamma u)
                (mfderiv 𝓘(Real, Real) I gamma u 1)
                (mfderiv 𝓘(Real, Real) I gamma u 1) = 1 by
              simpa only [g] using hu,
            Real.sqrt_one, div_one]
        _ = -(∫ u in (0 : Real)..ell, R u) := by
          rw [intervalIntegral.integral_neg]
    rw [← hint]
    exact h
  have hsub : HasDerivAt (fun s : Real ↦ T - s) (-1) tau := by
    exact (hasDerivAt_id tau).const_sub T
  let d : Real := (-(∫ t in (0 : Real)..ell, R t)) * (-1)
  have hphiDeriv : HasDerivAt phi d tau := by
    convert! hforward.comp tau hsub using 1
  have hd : d = ∫ t in (0 : Real)..ell, R t := by
    dsimp only [d]
    ring
  refine ⟨phi, d, ?_, hupper, hphiDeriv, ?_⟩
  · exact hcontact
  · calc
      d = ∫ t in (0 : Real)..ell, R t := hd
      _ ≤ (Module.finrank Real E - 1 : Real) * (2 / r) +
          A * (4 * r / 3) := hRicInt
      _ = 2 * ((Module.finrank Real E : Real) - 1) *
          ((2 / 3 : Real) * K * r + 1 / r) := by
        simp only [A]
        ring

end AncientKRF.Paper
end
