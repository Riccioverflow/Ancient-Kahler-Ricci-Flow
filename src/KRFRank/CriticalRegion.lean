import KRFRank.NegativeProduct
import KRFRank.CriticalSums

/-! # Estimates on shrinking neighborhoods and the contribution of degenerate points -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {σ : ℝ}
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ} {S : Finset M} {V : Set M}
variable [CompactSpace M]

def remainder (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (S : Finset M) (φ : ℝ → ℝ) :=
  (∫ x, deriv (deriv φ) (f x) ∂μg g) - ∑ x ∈ S, residue φ g f x

structure CriticalData (g : SmoothRiemannianMetric I₄ M) (J : TangentJ I₄ M)
    (f : C^∞⟮I₄,M;ℝ⟯) (S : Finset M) : Prop where
  soliton : gradientRicciSoliton g f 1
  normalized : hamiltonNormalized g f 1
  kahler : IsKahler g J
  bk : ∀ x, BKAt g J x
  mem : ∀ x, x ∈ S ↔ gradFun g f x = 0 ∧ hessianProduct g x ≠ 0
  bound : ∀ p, gradFun g f p = 0 → hessianProduct g p = 0 →
    ∃ c > (0:ℝ), ∀ᶠ x in 𝓝 p, c * (f x - metricScalarAt g x) ≤ -hessianProduct g x

structure CriticalRegion (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (S : Finset M)
    (V : Set M) : Prop where
  opened : IsOpen V
  sep : ∀ x ∈ S, x ∉ closure V
  cover : ∀ x, gradFun g f x = 0 → x ∈ S ∨ x ∈ V

theorem CriticalData.region (h : CriticalData g J f S)
    {X : Type*} {l : Filter X} {P : X → M → Prop}
    (hp : ∀ p, gradFun g f p = 0 → hessianProduct g p = 0 →
      ∀ᶠ z in l ×ˢ 𝓝 p, P z.1 z.2) :
    ∃ V, CriticalRegion g f S V ∧ ∀ᶠ t in l, ∀ x ∈ V, P t x := by
  let K := {p | gradFun g f p = 0} ∩ {p | hessianProduct g p = 0}
  have hK : IsCompact K := (critical_compact h.kahler f).inter_right
    (isClosed_eq (product_smooth g).continuous continuous_const)
  have ht : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 :=
    hK.mem_prod_nhdsSet_of_forall (l := l) fun p h => hp p h.1 h.2
  obtain ⟨A,hA,B,hB,hh⟩ := eventually_prod_iff.mp ht
  have hb : (S : Set M)ᶜ ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.mpr fun x hx =>
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds (fun he => ((h.mem x).mp he).2 hx.2)
  obtain ⟨V,hV,hs,hc⟩ := hK.exists_isOpen_closure_subset (inter_mem hB hb)
  refine ⟨V,⟨hV,fun x hx hh => (hc hh).2 hx,?_⟩,?_⟩
  · intro x hx
    by_cases hz : hessianProduct g x = 0
    · exact .inr (hs ⟨hx,hz⟩)
    exact .inl ((h.mem x).mpr ⟨hx,hz⟩)
  exact hA.mono fun _ ht x hx => hh ht (hc (subset_closure hx)).1

theorem CriticalData.limit (h : CriticalData g J f S) (hv : CriticalRegion g f S V)
    (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun ε => ∫ x in V, localTerm φ ε g f x ∂μg g) (𝓝[>] (0:ℝ))
      (𝓝 (remainder g f S φ)) :=
  residue_remainder h.soliton h.normalized h.kahler h.bk hφ S
    (fun x hx => (h.mem x).mp hx) hv.opened hv.sep (fun x hx _ => hv.cover x hx)

theorem CriticalData.integrable (h : CriticalData g J f S) (hφ : ContDiff ℝ ∞ φ)
    {ε : ℝ} (hε : 0 < ε) : Integrable (localTerm φ ε g f) (μg g) :=
  (localization h.soliton h.normalized h.kahler finrank_euclideanSpace_fin h.bk hφ hε).1

theorem CriticalData.remainder_le (h : CriticalData g J f S) (hφ : ContDiff ℝ ∞ φ)
    (hp : ∀ p, gradFun g f p = 0 → hessianProduct g p = 0 →
      ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 p, localTerm φ z.1 g f z.2 ≤ 0) :
    remainder g f S φ ≤ 0 := by
  obtain ⟨V,hV,ht⟩ := h.region (P := fun ε x => localTerm φ ε g f x ≤ 0) hp
  apply le_of_tendsto (h.limit hV hφ)
  filter_upwards [ht] with ε hε
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem hV.opened.measurableSet] with x hx
  exact hε x hx

end AncientKRF.Soliton
end
