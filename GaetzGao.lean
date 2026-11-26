import GaetzGao.Support

/-!
# Gaetz–Gao, Conjecture 7

The coefficients are defined directly by counting permutations in Theorem 5.
`productCoeff m S i j h` is the ordinary Cauchy product at degree h.
-/
namespace GaetzGao

theorem coefficient_inequality {m S} (G : DescentSet m S) {i j : Nat}
    (hi : 1 ≤ i) (hij : i ≤ j) (h : Nat) :
    productCoeff m S (i-1) (j+1) h ≤ productCoeff m S i j h := by
  by_cases edge : i = 1
  · subst i
    have hz : productCoeff m S 0 (j+1) h = 0 := by
      apply total_vanish
      intro r _; simp [coeff_zero_at_zero G r]
    exact hz ▸ Nat.zero_le _
  · have inner := interior_coefficients G (a := i-1) (b := j-1) (by omega) (by omega) h
    rwa [show j-1+2 = j+1 by omega, show i-1+1 = i by omega, show j-1+1 = j by omega] at inner

/-- The full support in k and the nonnegative integer coefficient in every
degree of a_i a_j - a_(i-1) a_(j+1). This includes the diagonal i=j. -/
theorem conjecture7 (m : Nat) (S : Nat → Prop) (G : DescentSet m S) :
    (∀ k, (∃ h, 0 < coeff m S k h) ↔ 1 ≤ k ∧ k ≤ m) ∧
    (∀ i j, 1 ≤ i → i ≤ j → ∀ h,
      0 ≤ (productCoeff m S i j h : Int) - (productCoeff m S (i-1) (j+1) h : Int)) := by
  refine ⟨support_iff G, ?_⟩
  intro i j hi hij h
  have := coefficient_inequality G hi hij h
  omega

end GaetzGao
