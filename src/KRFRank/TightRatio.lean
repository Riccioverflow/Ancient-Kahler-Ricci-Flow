import KRFRank.TightSelection

/-! # Positive signed contributions of interior points when endpoint nullities sum to n minus four -/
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

variable {x : M} {a b : ℝ}

omit [NeZero n] [ConnectedSpace M] [CompactSpace M] [SigmaCompactSpace M] in
theorem StrictShrinker.two_coeff (h : StrictShrinker G J f) (hm : n = 2*(d+e))
    (ha : Module.finrank ℝ (weightSpace G x a) = 2*d)
    (hs : ∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ c = b) :
    coeff G x (d+e) = a^d * b^e := by
  obtain ⟨u,c,hu,hc⟩ := weight_basis h.kahler h.positive x
  have ht := trace_law hc
  have hl : TraceOn c (coeff G x) Finset.univ := ⟨ht.first,ht.step⟩
  exact hl.two_weights (paired_spectrum h.kahler hu hc) d e
    (by rw [Finset.card_univ,Fintype.card_fin,finrank_euclideanSpace_fin,hm])
    ((weight_count hu hc a).trans ha) (fun i _ => hs _ _ (u.ne_zero i) (hc i))

omit [NeZero n] [ConnectedSpace M] [CompactSpace M] [SigmaCompactSpace M] in
theorem ratio_of_product (hc : coeff G x m = b^d * a^e) (ht : d+e = m) :
    signedRatio G f m (endList (f p) (f q) d e) x =
    ((f x-f p)/(-b))^d * ((f q-f x)/a)^e := by
  rw [signedRatio,hc,endList,rootsProduct_append,rootsProduct_replicate,rootsProduct_replicate,
    ← ht,pow_add,div_pow,div_pow,show -b = (-1)*b by ring,mul_pow,
    show f q-f x = (-1)*(f x-f q) by ring,mul_pow]
  have he : ((-1:ℝ)^d)⁻¹ = (-1:ℝ)^d := by rw [← inv_pow,inv_neg,inv_one]
  simp only [div_eq_mul_inv,mul_inv,he]
  ring

omit [SigmaCompactSpace M] in
theorem FastSlice.tight_ratio (H : FastSlice h p q r)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e)
    (hm : n = 2*m) (ht : d+e+2 = m)
    (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q) :
    ∃ a b : ℝ, 0 < a ∧ b < 0 ∧ a-b ≤ r ∧
      (∃ v, G.inner x v v = 1 ∧ Weight G x v a) ∧
      (∃ w, G.inner x w w = 1 ∧ Weight G x w b) ∧
      Module.finrank ℝ (weightSpace G x a) = 2*(e+1) ∧
      Module.finrank ℝ (weightSpace G x b) = 2*(d+1) ∧
      signedRatio G f m (endList (f p) (f q) (d+1) (e+1)) x =
        ((f x-f p)/(-b))^(d+1) * ((f q-f x)/a)^(e+1) := by
  obtain ⟨a,b,u,v,hu,hu',hv,hv',ha,hb,hw,_,_,_,h₁,h₂⟩ := H.saddle_ranks hx hp hq
  have h₃ := three_ranks h x ha hb
  have h₄ : Module.finrank ℝ (weightSpace G x a) = 2*(e+1) := by omega
  have h₅ : Module.finrank ℝ (weightSpace G x b) = 2*(d+1) := by omega
  have hz : Module.finrank ℝ (weightSpace G x 0) = 0 := by omega
  have hs := three_spectrum (x := x) h ha hb (by omega)
  refine ⟨a,b,ha,hb,hw,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩,h₄,h₅,?_⟩
  refine ratio_of_product ?_ (by omega)
  rw [show m = (d+1)+(e+1) by omega]
  apply h.two_coeff (by omega) h₅
  intro w c hne hc
  rcases hs _ _ hne hc with h|h|h
  · exact .inr h
  · exact .inl h
  rw [h] at hc
  exact (hne (weight_zero_of_rank hz _ hc)).elim


end Soliton
end AncientKRF
end
