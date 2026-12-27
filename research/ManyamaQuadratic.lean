import Target
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction
open scoped Moebius zeta

namespace ManyamaQuadratic

def multiplesSum (d X : ℕ) : ℤ :=
  ∑ j ∈ (Icc 1 X).filter (d ∣ ·), μ j

private theorem sum_divisor_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  rwa [coe_mul_zeta_apply, one_apply] at h

private theorem common_divisors_filter {X Y j k : ℕ}
    (hj : j ∈ Icc 1 X) (hk : k ∈ Icc 1 Y) :
    (Icc 1 (min X Y)).filter (fun d => d ∣ j ∧ d ∣ k) = (j.gcd k).divisors := by
  have hjp := (mem_Icc.mp hj).1
  have hkp := (mem_Icc.mp hk).1
  have hg : 0 < j.gcd k := Nat.gcd_pos_of_pos_left _ (by omega)
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · intro h
    exact ⟨h.2, hg.ne'⟩
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), le_min
      ((Nat.le_of_dvd (by omega) h.1).trans (mem_Icc.mp hj).2)
      ((Nat.le_of_dvd (by omega) h.2).trans (mem_Icc.mp hk).2)⟩, h⟩

private theorem pair_weight (j k : ℕ) :
    μ (j * k) = (if j.Coprime k then 1 else 0) * μ j * μ k := by
  by_cases h : j.Coprime k
  · rw [ite_eq_left h, one_mul]
    exact isMultiplicative_moebius.map_mul_of_coprime h
  · rw [ite_eq_right h, zero_mul, zero_mul]
    exact moebius_eq_zero_of_not_squarefree (h ∘ Nat.coprime_of_squarefree_mul)

theorem rectangle (X Y : ℕ) :
    (∑ j ∈ Icc 1 X, ∑ k ∈ Icc 1 Y, μ (j * k)) =
      ∑ d ∈ Icc 1 (min X Y), μ d * multiplesSum d X * multiplesSum d Y := by
  let w (d j : ℕ) : ℤ := if d ∣ j then μ j else 0
  have unfoldRow (d X : ℕ) : multiplesSum d X = ∑ j ∈ Icc 1 X, w d j := by
    simp only [multiplesSum, sum_filter, w]
  have expn (d : ℕ) : μ d * multiplesSum d X * multiplesSum d Y =
      ∑ j ∈ Icc 1 X, ∑ k ∈ Icc 1 Y, μ d * w d j * w d k := by
    simp only [unfoldRow, mul_sum, sum_mul]
    rw [sum_comm]
  simp only [expn]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [pair_weight]
  have hfilter := congrArg (fun s : Finset ℕ => ∑ d ∈ s, μ d)
    (common_divisors_filter hj hk)
  rw [sum_divisor_moebius] at hfilter
  have hs : (if j.Coprime k then (1 : ℤ) else 0) = if j.gcd k = 1 then 1 else 0 := rfl
  rw [hs, ← hfilter, sum_mul, sum_mul, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hdj : d ∣ j <;> by_cases hdk : d ∣ k <;> simp [w, hdj, hdk]

theorem square (n : ℕ) : manyamaSum n =
    ∑ d ∈ Icc 1 n, μ d * multiplesSum d n ^ 2 := by
  unfold manyamaSum
  rw [rectangle, min_self]
  refine sum_congr rfl fun d _ => ?_
  ring

theorem difference_of_squares (n : ℕ) : manyamaSum n =
    (∑ d ∈ (Icc 1 n).filter (fun d => μ d = 1), multiplesSum d n ^ 2) -
      ∑ d ∈ (Icc 1 n).filter (fun d => μ d = -1), multiplesSum d n ^ 2 := by
  rw [square]
  simp only [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have hm : |μ d| ≤ 1 := abs_moebius_le_one
  rw [abs_le] at hm
  have hc : μ d = 1 ∨ μ d = -1 ∨ μ d = 0 := by omega
  rcases hc with h | h | h <;> simp [h]

#print axioms rectangle
#print axioms square
#print axioms difference_of_squares

end ManyamaQuadratic
