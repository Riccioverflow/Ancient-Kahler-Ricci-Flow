import KRFRank.GeodesicPotential
import KRFRank.FixedDirections
import KRFRank.PlaneFrame

/-! # Splitting the gradient along a fixed geodesic from a critical point -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b : ℝ}

variable {f : C^∞⟮I,M;ℝ⟯}

local notation "D" => velocity (I := I) γ 
variable [CompactSpace M] {hk : IsKahler g J} {T a : ℝ}

omit [CompactSpace M] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem fixed_pair_orthogonal {x : M} {w u v : TangentSpace I x} {c s : ℝ}
    (ha : ∀ x v w, g.inner (A x) (mfderiv I I A x v) (mfderiv I I A x w) = g.inner x v w)
    (hx : A x = x) (hw : (mfderiv I I A x w : E) = (w:E))
    (hu : (mfderiv I I A x u : E) = c • (u:E) + s • (v:E))
    (hv : (mfderiv I I A x v : E) = c • (v:E) + (-s) • (u:E))
    (he : s^2+c^2 = 1) (hn : c ≠ 1) :
    g.inner x w u = 0 ∧ g.inner x w v = 0 := by
  let H (y : M) (a b : E) := g.inner y a b
  have hl (z : TangentSpace I x) :
      g.inner x w (mfderiv I I A x z) = g.inner x w z := by
    have h : H (A x) (mfderiv I I A x w) (mfderiv I I A x z) = H x w z := ha x w z
    rw [hw,hx] at h
    exact h
  have h₁ := hl u
  have h₂ := hl v
  rw [show (mfderiv I I A x u : TangentSpace I x) = c • u + s • v from hu,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h₁
  rw [show (mfderiv I I A x v : TangentSpace I x) = c • v + (-s) • u from hv,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,← sub_eq_add_neg] at h₂
  refine ⟨circle_orthogonal he h₁ h₂ hn,?_⟩
  exact circle_orthogonal (s := -s) (by rwa [neg_sq]) (by rwa [neg_mul,← sub_eq_add_neg])
    (by rwa [neg_mul,sub_neg_eq_add]) hn

theorem normal_turn (hs : gradientRicciSoliton g f 1)
    (hc : ContMDiff Iᵣ I ∞ γ) (hp : gradFun g f (γ 0) = 0)
    (hh : ∀ s, action hk f T (γ s) = γ s)
    (hU : ParallelSegment g γ U b)
    (hJ : ParallelSegment g γ (fun s => J (γ s) (U s)) b)
    (hu : Weight g (γ 0) (U 0) a) (ht : t ∈ Icc 0 b) :
    let L := mfderiv I I (action hk f T) (γ t)
    let v := J (γ t) (U t)
    ((L (U t) : E) = Real.cos (a*T) • (U t : E) + Real.sin (a*T) • (v:E)) ∧
    ((L v : E) = Real.cos (a*T) • (v:E) + (-Real.sin (a*T)) • (U t:E)) := by
  refine ⟨hU.turn hJ hc (action_isometry hk hs T) hh (hu.linearization hk hs hp T) ht,
    hJ.turn hU hc (action_isometry hk hs T) hh ?_ ht⟩
  rw [(hu.rotate hk).linearization hk hs hp T,hk.square,smul_neg,neg_smul]

theorem grad_radial (hs : gradientRicciSoliton g f 1) (hd : Module.finrank ℝ E = 4)
    (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (hp : gradFun g f (γ 0) = 0)
    (hh : ∀ s, action hk f T (γ s) = γ s)
    (hD : g.inner (γ 0) (D 0) (D 0) = 1)
    (hU : ParallelSegment g γ U b) (hJ : ParallelSegment g γ (fun s => J (γ s) (U s)) b)
    (hu : Weight g (γ 0) (U 0) a) (hn : Real.cos (a*T) ≠ 1)
    (h₁ : g.inner (γ 0) (U 0) (U 0) = 1)
    (h₂ : g.inner (γ 0) (D 0) (U 0) = 0)
    (h₃ : g.inner (γ 0) (D 0) (J (γ 0) (U 0)) = 0) (ht : t ∈ Icc 0 b) :
    gradFun g f (γ t) = g.inner (γ t) (gradFun g f (γ t)) (D t) • D t := by
  have hv : ParallelSegment g γ D b := fun s _ => velocity_stationary hc hg s
  have he := adapted hk ((hv.inner hv hc ht).trans hD) ((hU.inner hU hc ht).trans h₁)
    ((hv.inner hU hc ht).trans h₂) ((hv.inner hJ hc ht).trans h₃)
  have ha : (mfderiv I I (action hk f T) (γ t) (gradFun g f (γ t)) : E) =
      (gradFun g f (γ t) : E) := by
    rw [action_grad hk hs]
    exact congrArg (fun y => (gradFun g f y : E)) (hh t)
  obtain ⟨h₄,h₅⟩ := normal_turn hs hc hp hh hU hJ hu ht
  obtain ⟨hx,hy⟩ := fixed_pair_orthogonal (action_isometry hk hs T) (hh t) ha h₄ h₅
    (Real.sin_sq_add_cos_sq _) hn
  have h := he.coordinates hd (gradFun g f (γ t))
  let G := gradFun g f (γ t)
  change g.inner (γ t) (D t) G • D t + g.inner (γ t) (J (γ t) (D t)) G • J (γ t) (D t) +
    g.inner (γ t) (U t) G • U t + g.inner (γ t) (J (γ t) (U t)) G • J (γ t) (U t) = G at h
  rw [g.symm _ _ G,g.symm _ (J (γ t) (D t)) G,g.symm _ (U t) G,g.symm _ (J (γ t) (U t)) G] at h
  dsimp only [G] at h
  rw [hx,hy,grad_perpendicular hk hs hc hg hp t,zero_smul,zero_smul,zero_smul,
    add_zero,add_zero,add_zero] at h
  exact h.symm

end AncientKRF.Soliton
end
