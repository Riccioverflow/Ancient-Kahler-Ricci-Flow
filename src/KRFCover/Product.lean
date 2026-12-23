import KRFCover.Isometry
import KRFCover.Average
import KRFCover.Positive
import KRFWhole.Flat

/-! # Finite order holomorphic isometries of a compact factor times a vector space -/
noncomputable section
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF.Cover
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompactSpace M] [ConnectedSpace M] [BoundarylessManifold I M] {J : TangentJ I M}

/-- Only the first component of the complex linearity equation is needed.
This includes the case of a zero-dimensional factor at either end. -/
theorem fixed_on_product_of_positive
    (hk : IsKahler g J) (hc : PositiveHolomorphic g J)
    (hr : ∀ x (u : TangentSpace I x), u ≠ 0 → 0 < ricciTensor g x u u)
    {Φ : (M × V) ≃ₘ⟮I.prod 𝓘(ℝ,V),I.prod 𝓘(ℝ,V)⟯ (M × V)}
    (hi : pullbackMetricCross (g.prod (euclideanMetric (E := V))) Φ =
      g.prod (euclideanMetric (E := V)))
    (hj : ∀ (x : M × V) (v : TangentSpace I x.1),
      (mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x (J x.1 v,0)).1 =
        J (Φ x).1 ((mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x (v,0)).1))
    {d : ℕ} (hd : 0 < d) (hp : ∀ x, Φ^[d] x = x) : ∃ x, Φ x = x := by
  obtain ⟨φ,ψ,he,hφ,hψ⟩ := split_isometry hr hi
  subst Φ
  have hfix : ∃ p, φ p = p := by
    by_cases hn : Module.finrank ℝ E = 0
    · let := Whole.point I M hn
      exact ⟨Classical.arbitrary M,Subsingleton.elim _ _⟩
    let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    apply fixed_point hk hc φ
    · intro p v w
      rw [← pullbackMetricCross_inner,hφ]
    · intro p v
      have h := hj (p,0) v
      rw [Diffeomorph.coe_prodCongr, mfderiv_prodMap
        (φ.contMDiff.mdifferentiableAt (by decide))
        (ψ.contMDiff.mdifferentiableAt (by decide))] at h
      exact h
  obtain ⟨p,hp'⟩ := hfix
  have hs (i : ℕ) : ((φ.prodCongr ψ)^[i] (p,0)).2 = ψ^[i] 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply' ψ,← ih]
      rfl
  obtain ⟨z,hz⟩ := euclidean_fixed hψ hd ((hs d).symm.trans (congrArg Prod.snd (hp (p,0))))
  exact ⟨(p,z),Prod.ext hp' hz⟩

theorem fixed_on_product
    (hk : IsKahler g J) (hc : NonnegativeOperator g)
    (hr : ∀ x (u : TangentSpace I x), u ≠ 0 → 0 < ricciTensor g x u u)
    {Φ : (M × V) ≃ₘ⟮I.prod 𝓘(ℝ,V),I.prod 𝓘(ℝ,V)⟯ (M × V)}
    (hi : pullbackMetricCross (g.prod (euclideanMetric (E := V))) Φ =
      g.prod (euclideanMetric (E := V)))
    (hj : ∀ (x : M × V) (v : TangentSpace I x.1),
      (mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x (J x.1 v,0)).1 =
        J (Φ x).1 ((mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x (v,0)).1))
    {d : ℕ} (hd : 0 < d) (hp : ∀ x, Φ^[d] x = x) : ∃ x, Φ x = x :=
  fixed_on_product_of_positive hk (positive_holomorphic hk hc hr) hr hi hj hd hp

end AncientKRF.Cover
end
