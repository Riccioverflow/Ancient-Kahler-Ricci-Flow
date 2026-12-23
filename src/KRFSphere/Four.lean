import KRFSurface.Parameter
import KRFSurface.Extension
import KRFSphere.Piece

/-! # The noncompact, nonflat limit in real dimension four contains an immersed sphere -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF.Sphere
set_option maxHeartbeats 1600000
open scoped Eternal
open DifferentialGeometry.Geometry.Metric.RicciSoliton

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {P : PointedRiemannianManifold.{u} (𝓡 n)}
  {B : TangentJ (𝓡 n) P.M} {V : ℕ → TangentJ (𝓡 n) P.M}

open DifferentialGeometry.Topology.Morse
attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact

variable {u : C^∞⟮𝓡 n, P.M; ℝ⟯}

/-- This definition uses precisely the chart required by the strict PSH test.
Both charts are smooth immersions, including the chart at infinity. -/
structure AffineSphere (B : TangentJ (𝓡 n) P.M) (v : OnePoint ℂ → P.M) : Prop where
  continuous : Continuous v
  holomorphic : Holomorphic B (fun z : ℂ => v z)
  regular : ∀ z w : ℂ, w ≠ 0 → mfderiv 𝓘(ℝ,ℂ) (𝓡 n) (fun y : ℂ => v y) z w ≠ 0
  pole : Surface.PoleChart (E := EuclideanSpace ℝ (Fin n)) v

theorem AffineSphere.two_charts {v : OnePoint ℂ → P.M} (h : AffineSphere (P := P) B v)
    (hk : IsKahler P.metric B) :
    Holomorphic B (fun z : ℂ => v z) ∧
      ∃ w : ℂ → P.M, Holomorphic B w ∧
        (∀ z a : ℂ, a ≠ 0 → mfderiv 𝓘(ℝ,ℂ) (𝓡 n) w z a ≠ 0) ∧
        w 0 = v OnePoint.infty ∧ ∀ z : ℂ, z ≠ 0 → w z = v ((4/z : ℂ) : OnePoint ℂ) :=
  ⟨h.holomorphic,h.pole.holomorphic hk h.holomorphic⟩

theorem AffineSphere.nonconstant {v : OnePoint ℂ → P.M} (h : AffineSphere (P := P) B v) :
    ∃ x y : ℂ, v x ≠ v y := by
  by_contra! he
  have h0 := h.regular 0 1 one_ne_zero
  rw [show (fun y : ℂ => v y) = fun _ : ℂ => v ((0:ℂ) : OnePoint ℂ) from funext fun y => he y 0,
    mfderiv_const] at h0
  exact h0 rfl

theorem Shrinker.sphere_four (h : Shrinker P B u) (hn : ¬CompactSpace P.M) (hd : n = 4) :
    ∃ v, AffineSphere (P := P) B v := by
  obtain ⟨d,k,C,i,hd',_,hk,he,hi,hin⟩ := h.compact_piece hn
  have h2 : Module.finrank ℝ (MorseModel d) = 2 := by simp [MorseModel]; omega
  obtain ⟨e,hu,hc,hpole⟩ := C.data.riemann_sphere h2
  let v (z : ℂ) := e z
  let f := i ∘ v
  have hD (z w : ℂ) : mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z w =
      mfderiv 𝓘(ℝ,MorseModel d) (𝓡 n) i (v z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,MorseModel d) v z w) :=
    mfderiv_comp_apply z (hi.smooth.mdifferentiableAt (by decide))
      (hu.smooth.mdifferentiableAt (by decide)) w
  refine ⟨i ∘ e,hi.smooth.continuous.comp e.continuous,⟨hi.smooth.comp hu.smooth,?_⟩,?_,
    hpole.post hi.smooth hin⟩
  · intro z
    change mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z Complex.I = B (i (v z)) (mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z (1:ℂ))
    rw [hD,hD,← hi.complex]
    exact congrArg (mfderiv 𝓘(ℝ,MorseModel d) (𝓡 n) i (v z)) (hu.cr z)
  · intro z w hw
    change mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z w ≠ 0
    rw [hD]
    exact fun hz => hc.nonzero z w hw (hin _ (hz.trans (map_zero _).symm))

theorem Shrinker.four_obstruction (h : Shrinker P B u)
    (ha : SphereFreeApproximation P B V) (hd : n = 4) :
    ∃ v : OnePoint ℂ → P.M, AffineSphere (P := P) B v ∧
      ∃ x y : ℂ, v x ≠ v y ∧
        ∀ᶠ i in atTop, ¬ Holomorphic (V i) (fun z : ℂ => v z) := by
  obtain ⟨v,hv⟩ := h.sphere_four ha.noncompact hd
  obtain ⟨x,y,hxy⟩ := hv.nonconstant
  refine ⟨v,hv,x,y,hxy,?_⟩
  filter_upwards [ha.constant _ (isCompact_range hv.continuous)] with i hi hh
  exact hxy (hi _ hh (fun z => ⟨z,rfl⟩) x y)

end AncientKRF.Sphere
end
