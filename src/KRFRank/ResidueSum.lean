import KRFRank.FiniteContribution

/-! # Localization with a separate term at the degenerate critical set -/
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

theorem residue_sum (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hφ : ContDiff ℝ ∞ φ)
    (S : Finset M) (hS : ∀ x ∈ S, gradFun g f x = 0 ∧ hessianProduct g x ≠ 0)
    (hcover : ∀ x, gradFun g f x = 0 → f x ∈ tsupport φ → x ∈ S) :
    (∫ x, deriv (deriv φ) (f x) ∂μg g) = ∑ x ∈ S, residue φ g f x := by
  obtain ⟨U,ho,hsub,_,hl⟩ :=
    finite_contribution hs hn hk hb hφ S hS (W := univ) (fun _ _ => univ_mem)
  exact tendsto_nhds_unique (concentration hs hn hk finrank_euclideanSpace_fin hb hφ ho
    (fun x hx hφx => hsub (hcover x hx hφx))) hl

theorem residue_remainder (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hφ : ContDiff ℝ ∞ φ)
    (S : Finset M) (hS : ∀ x ∈ S, gradFun g f x = 0 ∧ hessianProduct g x ≠ 0)
    {V : Set M} (hV : IsOpen V) (hsep : ∀ x ∈ S, x ∉ closure V)
    (hcover : ∀ x, gradFun g f x = 0 → f x ∈ tsupport φ → x ∈ S ∨ x ∈ V) :
    Tendsto (fun ε => ∫ x in V, localTerm φ ε g f x ∂μg g) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ x, deriv (deriv φ) (f x) ∂μg g) - ∑ x ∈ S, residue φ g f x)) := by
  obtain ⟨U,ho,hsub,hu,hl⟩ := finite_contribution hs hn hk hb hφ S hS
    (W := (closure V)ᶜ) (fun x hx => isClosed_closure.isOpen_compl.mem_nhds (hsep x hx))
  have hd : Disjoint U V := Set.disjoint_left.mpr fun _ h h' => (hu h) (subset_closure h')
  have ht := concentration hs hn hk finrank_euclideanSpace_fin hb hφ (ho.union hV)
    (fun x hx hφx => (hcover x hx hφx).imp (fun h => hsub h) id)
  refine (ht.sub hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi := (localization hs hn hk finrank_euclideanSpace_fin hb hφ (show 0 < ε from hε)).1
  rw [setIntegral_union hd hV.measurableSet hi.integrableOn hi.integrableOn,add_sub_cancel_left]

end AncientKRF.Soliton
end
