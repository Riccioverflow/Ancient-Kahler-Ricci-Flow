import KRFRank.IsolatedResidue

/-! # Localizing tests supported away from the degenerate critical values -/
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
variable {D : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ}

variable [CompactSpace M]

def residue (φ : ℝ → ℝ) (g : SmoothRiemannianMetric I₄ M) (f : M → ℝ) (p : M) :=
  residueMass * (8 * φ (f p) / hessianProduct g p)

theorem nondegenerate_limit (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hφ : ContDiff ℝ ∞ φ)
    (hp : gradFun g f p = 0) (hd : hessianProduct g p ≠ 0) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧
      Tendsto (fun ε => ∫ x in U, localTerm φ ε g f x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 (residue φ g f p)) := by
  obtain ⟨e,a,b,hw⟩ := weight_frame hk (hb p) finrank_euclideanSpace_fin
  rw [hessianProduct_eq hw] at hd
  have ha : a ≠ 0 := by intro he; simp [he] at hd
  have hb' : b ≠ 0 := by intro he; simp [he] at hd
  have he : residue φ g f p = residueMass * (φ (f p)/(a*b)) := by
    rw [residue,hessianProduct_eq hw]
    field_simp
  rw [he]
  exact hw.local_contribution ha hb' hs hn hk hb hp hφ hV

theorem finite_contribution (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hφ : ContDiff ℝ ∞ φ)
    (S : Finset M) (hS : ∀ x ∈ S, gradFun g f x = 0 ∧ hessianProduct g x ≠ 0)
    {W : Set M} (hW : ∀ x ∈ S, W ∈ 𝓝 x) :
    ∃ U : Set M, IsOpen U ∧ (S : Set M) ⊆ U ∧ U ⊆ W ∧
      Tendsto (fun ε => ∫ x in U, localTerm φ ε g f x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 (∑ x ∈ S, residue φ g f x)) := by
  classical
  obtain ⟨V,hV,hdis⟩ := S.finite_toSet.t2_separation
  have h (x : M) (hx : x ∈ S) := nondegenerate_limit hs hn hk hb hφ
    (hS x hx).1 (hS x hx).2 (inter_mem ((hV x).2.mem_nhds (hV x).1) (hW x hx))
  choose! A ho hx ha hl using h
  have hpair : (S : Set M).PairwiseDisjoint A :=
    fun x hx y hy hn => (hdis hx hy hn).mono
      ((ha x hx).trans inter_subset_left) ((ha y hy).trans inter_subset_left)
  refine ⟨⋃ x ∈ S, A x,isOpen_biUnion (fun x h => ho x h),
    fun x h => mem_iUnion₂.mpr ⟨x,h,hx x h⟩,
    iUnion₂_subset fun x h => (ha x h).trans inter_subset_right,?_⟩
  refine (tendsto_finsetSum S hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi := (localization hs hn hk finrank_euclideanSpace_fin hb hφ (show 0 < ε from hε)).1
  exact (integral_biUnion_finset S (fun x h => (ho x h).measurableSet) hpair
    (fun _ _ => hi.integrableOn)).symm

end AncientKRF.Soliton
end
