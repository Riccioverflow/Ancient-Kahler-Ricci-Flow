import KRFRank.FieldStrain
import KRFRank.StrainZero

/-! # Uniqueness and complex linearity of covariant variations -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Analysis.ODE

namespace AncientKRF.Sphere.Dolbeault
open TwoPlanes
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {X : SmoothField I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "TM" => TangentBundle I M

def HolField (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (X : SmoothField I M) : Prop :=
  ∀ x v, leviCivitaConnection g X x (J x v) = J x (leviCivitaConnection g X x v)

structure LinearVariation (g : SmoothRiemannianMetric I M) (X : SmoothField I M)
    (γ : ℝ → M) (U : ∀ t, TangentSpace I (γ t)) : Prop where
  regular : ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨γ t,U t⟩ : TM))
  ode : ∀ t, covDerivAlong g γ U t = leviCivitaConnection g X (γ t) (U t)

variable {γ : ℝ → M} {U V : ∀ t, TangentSpace I (γ t)}

omit [CompleteSpace E] in
theorem LinearVariation.rotate (h : LinearVariation g X γ U) (hk : IsKahler g J)
    (hX : HolField g J X) : LinearVariation g X γ (fun t => J (γ t) (U t)) := by
  have hh (t : ℝ) := Cover.rotate_along hk U t (h.regular t)
  refine ⟨fun t => (hh t).1,fun t => ?_⟩
  rw [(hh t).2,h.ode,hX]

omit [I.Boundaryless] [T2Space M] [CompleteSpace E] in
theorem LinearVariation.diff (h : LinearVariation g X γ U) (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt γ U t) t :=
  (mdifferentiableAt_tangentField_iff.mp ((h.regular t).mdifferentiableAt (by decide))).2

theorem LinearVariation.unique [CompactSpace M] (h : LinearVariation g X γ U)
    (k : LinearVariation g X γ V) (h₀ : U 0 = V 0) (t : ℝ) : U t = V t := by
  let W := fun t => (-1 : ℝ) • V t
  let Z := fun t => U t + W t
  let f := fun s => g.inner (γ s) (Z s) (Z s)
  let r := fun s => 2 * g.inner (γ s) (leviCivitaConnection g X (γ s) (Z s)) (Z s)
  have hd (s : ℝ) : HasDerivAt f (r s) s := by
    have hw : DifferentiableAt ℝ (chartRepAt γ W s) s := by
      unfold W
      rw [chartRepAt_smul]
      exact (k.diff s).const_smul _
    have hz : DifferentiableAt ℝ (chartRepAt γ Z s) s := by
      unfold Z
      rw [chartRepAt_add]
      exact (h.diff s).add hw
    have hh : ContMDiffAt Iᵣ I ∞ γ s :=
      (contMDiffAt_tangentField_iff.mp (h.regular s)).1
    have he := inner_self_hasDerivAt_along (by decide) g γ Z s hh hz
    have hc : covDerivAlong g γ Z s = leviCivitaConnection g X (γ s) (Z s) := by
      unfold Z
      rw [covDerivAlong_add g γ U W s (h.diff s) hw,h.ode,map_add]
      unfold W
      rw [covDerivAlong_smul,k.ode,map_smul]
    rw [hc] at he
    exact he
  obtain ⟨C,hC⟩ := strain_bound g X
  have hn (s : ℝ) : 0 ≤ f s := by
    by_cases hh : Z s = 0
    · simp [f,hh]
    exact (g.pos _ _ hh).le
  have hi : f 0 = 0 := by simp [f,Z,W,h₀]
  have hh : f t = 0 := energy_zero hd (fun s => hC (γ s) (Z s)) hn hi t
  have hz : Z t = 0 := by
    by_contra hne
    exact (g.pos _ _ hne).ne' hh
  simpa only [Z,W,neg_one_smul,← sub_eq_add_neg,sub_eq_zero] using hz


end AncientKRF.Sphere.Dolbeault
end
