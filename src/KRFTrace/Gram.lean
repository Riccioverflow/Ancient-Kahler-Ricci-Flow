import KRFTrace.Measure
noncomputable section
namespace AncientKRF.Harnack.Data
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.RicciFlow
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Data V)
  {ι : Type*} [Fintype ι] {e : ι → V} {x y : V} {X Y : ι → ℝ}

theorem gram_le (A g : Form V) (hs : ∀ u v, A u v = A v u)
    (hp : ∀ u, 0 ≤ A u u) (gs : ∀ u v, g u v = g v u)
    (he : ∀ v, Represents e (fun i => g v (e i)) v)
    (w : ι → V) :
    let G := fun i j => g (w i) (w j)
    let Z := fun i j => A (w i) (w j)
    (1 - ((∑ k, g (e k) (e k)) - polynomial G G)) *
      (∑ k, A (e k) (e k)) ≤ polynomial G Z := by
  let c := fun i k => g (w i) (e k)
  let G := fun i j => g (w i) (w j)
  have dot (u v : V) : ∑ i, g u (e i) * g v (e i) = g u v :=
    (he v).apply (g u) (map_add _) (fun r z => map_smul _ r z)
  have hG (i j) : (∑ k, c i k * c j k) = G i j := dot (w i) (w j)
  have h (k) : A (errorVec e w c k) (errorVec e w c k) ≤
      g (errorVec e w c k) (errorVec e w c k) * (∑ j, A (e j) (e j)) := by
    have z := trace_majorant A hs hp (he (errorVec e w c k))
    rw [dot] at z
    exact z
  have all := Finset.sum_le_sum (s := Finset.univ) fun k _ => h k
  rw [← Finset.sum_mul,error_trace A hs w c G (fun i => he (w i)) hG,
    error_trace g gs w c G (fun i => he (w i)) hG] at all
  dsimp only [G] at all
  dsimp
  linarith only [all]

def correction (G : ι → ι → ℝ) : ℝ :=
  1 - ((∑ _ : ι, (1 : ℝ)) - polynomial G G)

theorem polynomial_id [DecidableEq ι] (Z : ι → ι → ℝ) :
    polynomial (fun i j => if i = j then 1 else 0) Z = ∑ i, Z i i := by
  simp only [polynomial,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

theorem correction_id [DecidableEq ι] :
    correction (fun i j : ι => if i = j then 1 else 0) = 1 := by
  simp only [correction,polynomial_id,ite_true,sub_self,sub_zero]


theorem correction_le (G : ι → ι → ℝ) : correction G ≤ 1 := by
  classical
  unfold correction polynomial
  apply sub_le_self
  apply sub_nonneg.mpr
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : G i i * G i i ≤ ∑ j, G i j * G i j :=
    Finset.single_le_sum (f := fun j => G i j * G i j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_nonneg (G i i - 1)]

end AncientKRF.Harnack.Data
