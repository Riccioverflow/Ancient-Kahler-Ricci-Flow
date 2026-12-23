import KRFRank.SelectedBounds

/-! # Retaining all interior critical points under equality in the nullity estimate -/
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

def endList (l u : ℝ) (i j : ℕ) : List ℝ :=
  List.replicate i l ++ List.replicate j u

theorem endList_length (l u : ℝ) (i j : ℕ) :
    (endList l u i j).length = i+j := by simp [endList]

theorem endList_sum (l u : ℝ) (i j : ℕ) :
    (endList l u i j).sum = (i:ℝ)*l+(j:ℝ)*u := by simp [endList]

omit [SigmaCompactSpace M] in
theorem FastSlice.tight_selection (H : FastSlice h p q r) (hm : n = 2*m)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e) (ht : d+e+2 = m) :
    ∃ S : Finset M, Selected G f m (endList (f p) (f q) (d+1) (e+1)) S ∧
      (∀ x, x ∈ S ↔ gradFun G f x = 0 ∧ f p < f x ∧ f x < f q) ∧ 2 ≤ S.card := by
  classical
  have hz (x) (hx : gradFun G f x = 0) (h₁ : f p < f x) (h₂ : f x < f q) :
      Module.finrank ℝ (weightSpace G x 0) = 0 :=
    H.tight_middle (by omega) hx h₁ h₂
  have hf : {x | gradFun G f x = 0 ∧ f p < f x ∧ f x < f q}.Finite :=
    h.finite_nondegenerate.subset (fun _ hx => ⟨hx.1,hz _ hx.1 hx.2.1 hx.2.2⟩)
  let S := hf.toFinset
  have hs (x) : x ∈ S ↔ gradFun G f x = 0 ∧ f p < f x ∧ f x < f q := hf.mem_toFinset
  refine ⟨S,⟨?_,?_⟩,hs,?_⟩
  · intro x h
    obtain ⟨hx,h₁,h₂⟩ := (hs x).mp h
    exact ⟨hx,hz x hx h₁ h₂⟩
  · intro x hx
    rcases (H.range x).1.eq_or_lt with h₁|h₁
    · rw [← h₁]
      refine .inr ⟨d,by omega,fun u hu => ?_,?_⟩
      · rw [H.extreme_rank (x := p) (.inl fun v => (H.range v).1) hu.2,hd]
      simpa only [List.nil_append,endList] using
        rootsProduct_root [] (List.replicate (e+1) (f q)) (f p) (d+1)
    rcases (H.range x).2.eq_or_lt with h₂|h₂
    · rw [h₂]
      refine .inr ⟨e,by omega,fun u hu => ?_,?_⟩
      · rw [H.extreme_rank (x := q) (.inr fun v => (H.range v).2) hu.2,he]
      simpa only [List.append_nil,endList] using
        rootsProduct_root (List.replicate (d+1) (f p)) [] (f q) (e+1)
    exact .inl ⟨(hs x).mpr ⟨hx,h₁,h₂⟩,fun _ hy =>
      hz _ hy.1 (h₁.trans_eq hy.2.symm) (hy.2.trans_lt h₂)⟩
  obtain ⟨x,y,hx,hy,hp,hl,hq⟩ := H.four_levels
  exact Finset.one_lt_card.mpr ⟨x,(hs x).mpr ⟨hx,hp,hl.trans hq⟩,y,
    (hs y).mpr ⟨hy,hp.trans hl,hq⟩,fun he => hl.ne (congrArg f he)⟩


end Soliton
end AncientKRF
end
