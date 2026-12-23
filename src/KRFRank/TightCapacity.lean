import KRFRank.TightCenter

/-! # A necessary numerical inequality at equality in the endpoint nullity bound -/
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

theorem add_two_le {ι : Type*} {T : Finset ι} {F : ι → ℝ} {x : ι} {A B : ℝ}
    (hT : 2 ≤ T.card) (hx : x ∈ T) (hA : A ≤ F x) (hB : 0 ≤ B) (h : ∀ i ∈ T, B ≤ F i) :
    A+B ≤ ∑ i ∈ T, F i := by
  classical
  have hc : 0 < (T.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hc
  rw [← Finset.add_sum_erase _ _ hx]
  exact add_le_add hA ((h y (Finset.mem_of_mem_erase hy)).trans
    (Finset.single_le_sum (fun i hi => hB.trans (h i (Finset.mem_of_mem_erase hi))) hy))

theorem FastSlice.tight_capacity (H : FastSlice h p q r)
    (hd : Module.finrank ℝ (weightSpace G p 0) = 2*d)
    (he : Module.finrank ℝ (weightSpace G q 0) = 2*e)
    (hm : n = 2*m) (ht : d+e+2 = m) (hd' : 0 < d) (he' : 0 < e)
    (hv : normalizedShrinkerMass G f ≤ 1) :
    ((m:ℝ)+4) * (((m:ℝ)+e+2)^(d+1)*((m:ℝ)+d+2)^(e+1) + ((m:ℝ)+1)^m) ≤
      (m.factorial:ℝ)*((m:ℝ)+1)*Real.exp (m+1:ℝ) := by
  obtain ⟨S,hL,hS,hc⟩ := H.tight_selection hm hd he ht
  obtain ⟨x,a,b,hs⟩ := H.tight_saddle hd he hm ht
  have hx := (hS x).mpr ⟨hs.critical,hs.lower,hs.upper⟩
  have hl := H.selected_bound hm hv hL (by rw [endList_length]; omega) (m+1:ℝ)
  let L := endList (f p) (f q) (d+1) (e+1)
  have hi (y) (hy : y ∈ S) :
      (m:ℝ)+4 ≤ ((m:ℝ)+1)*(1+(m+1:ℝ)) - L.sum - f y := by
    obtain ⟨hy',hp,hq⟩ := (hS y).mp hy
    have hh := H.tight_center hd he hm ht he' hy' hp hq
    have hu : (e:ℝ) + 3 ≤ m := by exact_mod_cast (show e+3 ≤ m by omega)
    unfold L
    rw [endList_sum]
    push_cast
    linarith only [hh,hu]
  have hr := hs.improved_ratio hd' he' hm
  have hb := mul_le_mul (hi x hx) hr (by positivity) (le_trans (by positivity) (hi x hx))
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^m by positivity)
  refine le_trans ?_ hl
  have hn : (n:ℝ) = 2*m := by exact_mod_cast hm
  have heq : (((m:ℝ)+4)*(((m:ℝ)+e+2)^(d+1)*((m:ℝ)+d+2)^(e+1) + ((m:ℝ)+1)^m))*2^m =
      ((m:ℝ)+4)*(((n+2:ℝ)+2*(e+1:ℝ))^(d+1) * ((n+2:ℝ)+2*(d+1:ℝ))^(e+1)) +
      ((m:ℝ)+4)*(n+2:ℝ)^m := by
    rw [show (n+2:ℝ)+2*(e+1:ℝ) = 2*((m:ℝ)+e+2) by rw [hn]; ring,
        show (n+2:ℝ)+2*(d+1:ℝ) = 2*((m:ℝ)+d+2) by rw [hn]; ring,
        show (n+2:ℝ) = 2*((m:ℝ)+1) by rw [hn]; ring,mul_pow,mul_pow,mul_pow,
        show m = (d+1)+(e+1) by omega,pow_add]
    ring
  rw [heq]
  refine add_two_le hc hx hb (by positivity) ?_
  intro y hy
  obtain ⟨hy',hp,hq⟩ := (hS y).mp hy
  exact mul_le_mul (hi y hy) (H.ratio_lower hd he hm ht hy' hp hq) (by positivity)
    (le_trans (by positivity) (hi y hy))


end Soliton
end AncientKRF
end
