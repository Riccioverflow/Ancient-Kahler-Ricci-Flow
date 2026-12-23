import KRFRank.LocalResidue

/-! # Localizing tests supported away from the degenerate critical values -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton.Localization
open EntropyRigidity TwoPlanes

variable {n : ℕ}
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "Iₙ" => 𝓡 n

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {f : C^∞⟮𝓡 n,M;ℝ⟯} {p : M} {d : Fin n → ℝ}
  {e : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure Iₙ M
variable {φ : ℝ → ℝ}

variable [CompactSpace M]

variable [NeZero n] {m : ℕ}

omit [CompactSpace M] [NeZero n] in
theorem frame (hk : IsKahler g J) (hb : StrictBK g J) (x : M) :
    ∃ (e : Module.Basis (Fin n) ℝ (TangentSpace Iₙ x)) (d : Fin n → ℝ),
      (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ i, Weight g x (e i) (d i) := by
  obtain ⟨e,d,ho,hw⟩ := weight_basis hk hb x
  let ρ := finCongr (show n = Module.finrank ℝ Eu from finrank_euclideanSpace_fin.symm)
  refine ⟨e.reindex ρ.symm,d ∘ ρ,fun i j => ?_,fun i => ?_⟩
  · simp [ho]
  · simpa using hw (ρ i)

theorem nondegenerate_limit (hs : gradientRicciSoliton g f 1) (hm : n = 2*m)
    (hk : IsKahler g J) (hb : StrictBK g J) (hφ : ContDiff ℝ ∞ φ)
    (hp : gradFun g f p = 0) (hd : ∀ v, Weight g p v 0 → v = 0) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧
      Tendsto (fun ε => ∫ x in U, Newton.residue g f φ m ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 (mass n m * (φ (f p) / Newton.coeff g p m))) := by
  obtain ⟨e,d,ho,hw⟩ := frame hk hb p
  exact local_contribution ho hw hs hk hm hd hp hφ hV

theorem finite_contribution (hs : gradientRicciSoliton g f 1) (hm : n = 2*m)
    (hk : IsKahler g J) (hb : StrictBK g J) (hφ : ContDiff ℝ ∞ φ)
    (S : Finset M) (hS : ∀ x ∈ S, gradFun g f x = 0 ∧ ∀ v, Weight g x v 0 → v = 0)
    {W : Set M} (hW : ∀ x ∈ S, W ∈ 𝓝 x) :
    ∃ U : Set M, IsOpen U ∧ (S : Set M) ⊆ U ∧ U ⊆ W ∧
      Tendsto (fun ε => ∫ x in U, Newton.residue g f φ m ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 (mass n m * ∑ x ∈ S, φ (f x) / Newton.coeff g x m)) := by
  classical
  obtain ⟨V,hV,hdis⟩ := S.finite_toSet.t2_separation
  have h (x : M) (hx : x ∈ S) := nondegenerate_limit hs hm hk hb hφ
    (hS x hx).1 (hS x hx).2 (inter_mem ((hV x).2.mem_nhds (hV x).1) (hW x hx))
  choose! A ho hx ha hl using h
  have hpair : (S : Set M).PairwiseDisjoint A :=
    fun x hx y hy hn => (hdis hx hy hn).mono
      ((ha x hx).trans inter_subset_left) ((ha y hy).trans inter_subset_left)
  refine ⟨⋃ x ∈ S, A x,isOpen_biUnion (fun x h => ho x h),
    fun x h => mem_iUnion₂.mpr ⟨x,h,hx x h⟩,
    iUnion₂_subset fun x h => (ha x h).trans inter_subset_right,?_⟩
  rw [Finset.mul_sum]
  refine (tendsto_finsetSum S hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi := Newton.residue_integrable (g := g) (f := f) hφ (show 0 < ε from hε) m
  exact (integral_biUnion_finset S (fun x h => (ho x h).measurableSet) hpair
    (fun _ _ => hi.integrableOn)).symm

end AncientKRF.Soliton.Localization
end
