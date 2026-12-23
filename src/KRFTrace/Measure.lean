import KRFTrace.Sum
import KRFHarnack.TraceNull
noncomputable section
namespace AncientKRF.Harnack.Data
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.RicciFlow
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Data V)
  {ι : Type*} [Fintype ι] {e : ι → V} {x y : V} {X Y : ι → ℝ}

/-- A rank-one evaluation of a positive form is bounded by its trace.
The coordinates need only represent the vector. -/
theorem trace_majorant (A : Form V) (hs : ∀ u v, A u v = A v u)
    (hp : ∀ u, 0 ≤ A u u) (hx : Represents e X x) :
    A x x ≤ (∑ i, X i * X i) * (∑ j, A (e j) (e j)) := by
  have t : SeparatelyLinear (fun u v => A u v) := by
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;> simp
  have b (i j) :
      2 * (A (e i) (e j) * X i * X j) ≤
      X i * X i * A (e j) (e j) + X j * X j * A (e i) (e i) := by
    have p := hp (X i • e j - X j • e i)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      hs (e j) (e i)] at p
    linarith only [p]
  have agg := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => b i j
  have eq : (∑ i, ∑ j, X j * X j * A (e i) (e i)) =
      ∑ j, ∑ i, X j * X j * A (e i) (e i) := Finset.sum_comm
  rw [← bilinear_sum hx hx _ t]
  simp only [Finset.sum_add_distrib] at agg
  rw [eq] at agg
  simp only [← Finset.mul_sum] at agg
  rw [Finset.sum_mul]
  linarith only [agg]

def errorVec (e w : ι → V) (c : ι → ι → ℝ) (k : ι) : V :=
  e k - ∑ i, c i k • w i

def polynomial (G Z : ι → ι → ℝ) :=
  2 * (∑ i, Z i i) - ∑ i, ∑ j, G i j * Z i j

theorem error_trace (A : Form V) (hs : ∀ u v, A u v = A v u) (w : ι → V)
    (c G : ι → ι → ℝ) (hc : ∀ i, Represents e (c i) (w i))
    (hg : ∀ i j, (∑ k, c i k * c j k) = G i j) :
    (∑ k, A (errorVec e w c k) (errorVec e w c k)) =
      (∑ k, A (e k) (e k)) - polynomial G (fun i j => A (w i) (w j)) := by
  have lin (i) : ∑ k, c i k * A (w i) (e k) = A (w i) (w i) := by
    have b := (hc i).apply (A (w i)) (map_add _) (fun r u => map_smul _ r u)
    exact (Finset.sum_congr rfl (fun k _ => mul_comm (c i k) _)).trans b
  have sq (i j) : ∑ k, c i k * (c j k * A (w i) (w j)) = G i j * A (w i) (w j) := by
    rw [← hg, Finset.sum_mul]
    simp only [mul_assoc]
  have pt (k) : A (errorVec e w c k) (errorVec e w c k) =
      A (e k) (e k) - 2 * (∑ i, c i k * A (w i) (e k)) +
      ∑ i, ∑ j, c i k * (c j k * A (w i) (w j)) := by
    let u := ∑ i, c i k • w i
    have l : A u (e k) = ∑ i, c i k * A (w i) (e k) := by
      simp only [u,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    have q : A u u = ∑ i, ∑ j, c i k * (c j k * A (w i) (w j)) := by
      have once (v) : A u v = ∑ i, c i k * A (w i) v := by
        simp only [u,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      rw [once]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      simp only [u,map_sum,map_smul,smul_eq_mul]
    change A (e k - u) (e k - u) = _
    simp only [map_sub,LinearMap.sub_apply,hs (e k) u,l,q]
    ring
  simp only [pt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, Finset.sum_comm (f := fun k i => c i k * A (w i) (e k)),
    cyclic_sum (fun i j k => c i k * (c j k * A (w i) (w j)))]
  simp only [sq,lin,polynomial]
  ring

end AncientKRF.Harnack.Data
