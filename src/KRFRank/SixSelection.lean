import KRFRank.SixCritical

/-! # Localization outside one interior critical value in complex dimension three -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}

omit [SigmaCompactSpace M] in
theorem FastSlice.six_selection (H : FastSlice h p q r) (hn : n = 6) :
    ∃ (x : M) (S : Finset M), gradFun G f x = 0 ∧ f p < f x ∧ f x < f q ∧
      (∀ y, y ∈ S ↔ gradFun G f y = 0 ∧ f y ≠ f x) ∧
      Selected G f 3 [f x,f x] S ∧ 3 ≤ S.card ∧
      ∑ y ∈ S, (f x - f y)^2 / coeff G y 3 = 0 := by
  classical
  obtain ⟨x,hx,hp,hq,hi,hb⟩ := H.single_exception_six hn
  obtain ⟨S,hS,h₀⟩ := H.power_sum (m := 2) hn (by decide) (f x) (fun _ h => hb _ h.1) hi
  refine ⟨x,S,hx,hp,hq,hS,⟨?_,?_⟩,?_,h₀⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := (hS y).mp hy
    exact ⟨h₁,hi _ h₁ h₂⟩
  · intro y hy
    by_cases he : f y = f x
    · rw [he]
      exact .inr ⟨1,by decide,fun _ h => hb _ h.1,by
        simpa using rootsProduct_root [] [] (f x) 2⟩
    exact .inl ⟨(hS _).mpr ⟨hy,he⟩,fun _ h => hi _ h.1 (fun e => he (h.2.symm.trans e))⟩
  obtain ⟨y,hy,h₁,h₂,h₃⟩ := H.not_three hx hp hq
  have hm : ({p,y,q} : Finset M) ⊆ S := by
    refine Finset.insert_subset_iff.mpr ⟨((hS _).mpr ⟨H.lower,hp.ne⟩),?_⟩
    refine Finset.insert_subset_iff.mpr ⟨((hS _).mpr ⟨hy,h₃⟩),?_⟩
    exact Finset.singleton_subset_iff.mpr ((hS _).mpr ⟨H.upper,hq.ne'⟩)
  have he : ({p,y,q} : Finset M).card = 3 := by
    have hpy : p ≠ y := fun e => h₁.ne (congrArg f e)
    have hpq : p ≠ q := fun e => H.gap.ne (congrArg f e)
    have hyq : y ≠ q := fun e => h₂.ne (congrArg f e)
    simp [hpy,hpq,hyq]
  exact he.ge.trans (Finset.card_le_card hm)


end Soliton
end AncientKRF
end
