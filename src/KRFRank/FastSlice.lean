import KRFRank.ReturnLevels
import KRFRank.StrictShrinker

/-! # A pair of sharp Ricci directions in one fixed component -/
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


structure Soliton.FastSlice [CompactSpace M] (h : StrictShrinker G J f) (p q : M) (r : ℝ) :
    Prop where
  pos : 0 < r
  small : r < 1/2
  bound : WeightBound G r
  estimate : ∀ x : M, ∀ v, G.inner x v v = 1 →
    1/2 - r ≤ ricciTensor G x v v ∧ ricciTensor G x v v ≤ 1/2 + r
  lower : gradFun G f p = 0
  upper : gradFun G f q = 0
  gap : f p < f q
  range : ∀ x, f p ≤ f x ∧ f x ≤ f q
  first : ∃ u, G.inner p u u = 1 ∧ Weight G p u r
  last : ∃ v, G.inner q v v = 1 ∧ Weight G q v (-r)
  same : q ∈ fixedComponent (action h.kahler f (2*Real.pi/r)) p
  levels : ∀ x ∈ fixedComponent (action h.kahler f (2*Real.pi/r)) p,
    gradFun G f x = 0 → f x = f p ∨ f x = f q

theorem Soliton.StrictShrinker.fast_slice [CompactSpace M] [NeZero n]
    (h : StrictShrinker G J f) (hf : ∃ x y, f x ≠ f y) :
    ∃ (p q : M) (r : ℝ), FastSlice h p q r := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hk := h.kahler
  have hb := h.positive
  have hs := h.soliton
  obtain ⟨r,hr,hr',ha,p,_,_,hp,_,⟨u,hu,hw⟩,_⟩ := balanced_weights hk hb hs hf
  obtain ⟨_,q,hq,hg,_,v,hv,hv'⟩ := hw.both_signs hk hb hs hr ha hp hu (abs_of_pos hr)
  have h₁ := ha.bottom hk hb hs hu hw
  have h₂ := ha.top hk hb hs hv hv'
  have hlt : f p < f q := by
    by_contra! he
    obtain ⟨x,y,hxy⟩ := hf
    exact hxy (le_antisymm ((h₂ x).trans (he.trans (h₁ y))) ((h₂ y).trans (he.trans (h₁ x))))
  refine ⟨p,q,r,hr,hr',ha,ha.estimate hk hb,hp,hg,hlt,fun x => ⟨h₁ x,h₂ x⟩,
    ⟨u,hu,hw⟩,⟨v,hv,hv'⟩,hq,?_⟩
  intro x hx hcrit
  by_cases he : f x = f p
  · exact Or.inl he
  have hc := fixed_mem (action_fixed hk hp (2*Real.pi/r))
  rcases ha.two_levels hk hs hb hr hx hcrit ⟨p,hc,Ne.symm he⟩ with hm|hm
  · exact Or.inl (le_antisymm (hm p) (h₁ x))
  exact Or.inr (le_antisymm (h₂ x) (hm q))

theorem CompactFailure.fast_slice (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      ∃ hc : CompactSpace B.N, letI := hc
        ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯)
          (hs : StrictShrinker g B.complex f) (p q : B.N) (r : ℝ),
          FastSlice hs p q r ∧ ∃ x y, metricScalarAt g x ≠ metricScalarAt g y := by
  obtain ⟨d,a,B,h6,hd,he,hc,g,f,hs,hn,hf⟩ := h.strict_shrinker
  let := hc
  let : NeZero d := ⟨by omega⟩
  obtain ⟨p,q,r,hm⟩ := hs.fast_slice hf
  exact ⟨d,a,B,h6,hd,he,hc,g,f,hs,p,q,r,hm,hn⟩

end AncientKRF
end
