import GaetzGao.Coefficients

namespace GaetzGao
noncomputable section
open Classical
attribute [local instance] propDecidable

/- Appending a maximum realizes an ascent. Appending zero and shifting the
old letters up by one realizes a descent. Both operations preserve all older
comparisons. -/
private def extend (n : Nat) (down : Prop) (w : Word) : Word :=
  clip (n+1) fun i =>
    if i < n then w i + (if down then 1 else 0) else (if down then 0 else n)

private theorem extend_front {n i} (down : Prop) (w : Word) (hi : i < n) :
    extend n down w i = w i + (if down then 1 else 0) := by
  simp [extend, clip, hi, (by omega : i < n+1)]

private theorem extend_last (n) (down : Prop) (w : Word) :
    extend n down w n = (if down then 0 else n) := by simp [extend, clip]

private theorem extend_perm {n w} (H : Permutation n w) (down : Prop) :
    Permutation (n+1) (extend n down w) := by
  have distinct : ∀ i < n, extend n down w i ≠ extend n down w n := by
    intro i hi
    rw [extend_front _ _ hi, extend_last]
    have := H.bound i hi; by_cases h : down <;> simp [h] <;> omega
  constructor
  · intro i hi
    by_cases hold : i < n
    · rw [extend_front _ _ hold]
      have := H.bound i hold; split <;> omega
    · rw [show i = n by omega, extend_last]; split <;> omega
  · intro p hp q hq he
    by_cases h₁ : p < n <;> by_cases h₂ : q < n
    · rw [extend_front _ _ h₁, extend_front _ _ h₂] at he
      exact H.inj p h₁ q h₂ (by omega)
    · rw [show q = n by omega] at he; exact False.elim (distinct p h₁ he)
    · rw [show p = n by omega] at he; exact False.elim (distinct q h₂ he.symm)
    · omega
  · intro v hv
    by_cases hd : down
    · by_cases hz : v = 0
      · exact ⟨n, by omega, by simp [extend_last, hd, hz]⟩
      · obtain ⟨i,hi,he⟩ := H.onto (v-1) (by omega)
        exact ⟨i, by omega, by rw [extend_front _ _ hi, he, ite_eq_left hd]; omega⟩
    · by_cases hlast : v = n
      · exact ⟨n, by omega, by simp [extend_last, hd, hlast]⟩
      · obtain ⟨i,hi,he⟩ := H.onto v (by omega)
        exact ⟨i, by omega, by simp [extend_front _ _ hi, he, hd]⟩
  · intro i hi; simp [extend, clip, Nat.not_lt_of_ge hi]

theorem exists_pattern (m : Nat) (S : Mask) : ∃ σ, Permutation m σ ∧ Pattern m S σ := by
  induction m with
  | zero =>
    exact ⟨fun _ => 0, ⟨by omega, by omega, by omega, by simp⟩, by intro p hp; omega⟩
  | succ n ih =>
    obtain ⟨σ,H,P⟩ := ih
    refine ⟨extend n (S n) σ, extend_perm H _, ?_⟩
    intro p hp
    have h₀ : p < n := by omega
    rw [extend_front _ _ h₀]
    by_cases h₁ : p+1 < n
    · rw [extend_front _ _ h₁]
      simpa using P p h₁
    · have he : p+1 = n := by omega
      rw [he, extend_last]
      have hlt := H.bound p h₀
      by_cases hd : S n <;> simp [hd] <;> omega

theorem support_iff {m S} (G : DescentSet m S) (k) :
    (∃ h, 0 < coeff m S k h) ↔ 0 < k ∧ k ≤ m := by
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨w,H,_⟩ := coeff_pos_iff.mp hh
    have hm := (G.limits _ G.mem_max).1
    have he : m-1+1 = m := by omega
    have hd := (H.desc (m-1)).mpr (he ▸ G.mem_max)
    have hc := H.tail_enum.card
    have hle := count_le (tailSet m k w) m
    omega
  · rintro ⟨hk,hm⟩
    obtain ⟨σ,H,P⟩ := exists_pattern m S
    let T : Mask := fun v => v < k
    have hc : count T m = k := by
      have he : count T m = total (fun v => if v < k then 1 else 0) m := by
        apply total_congr; intro i _; by_cases h : i < k <;> simp [T,h]
      rw [he, total_cut (fun _ => 1) hm]; simp
    have hmin : select T 0 = 0 := select_rank (P := T) (x := 0) hk
    have code : Code m k S σ T := ⟨H,P,fun _ hv => Nat.lt_of_lt_of_le hv hm,hc,by simp [hmin]⟩
    obtain hh := code.admissible G hk
    exact ⟨_, coeff_pos_iff.mpr ⟨_,hh,rfl⟩⟩

theorem coeff_zero_at_zero {m S} (G : DescentSet m S) (h) : coeff m S 0 h = 0 := by
  by_cases hp : 0 < coeff m S 0 h
  · have hh := (support_iff G 0).mp ⟨h,hp⟩; omega
  · omega

/-- The coefficient sequences in q have finite support as well. -/
theorem coeff_zero_above_degree (m S k h) (high : (m+k)*(m+k) < h) : coeff m S k h = 0 := by
  by_cases hp : 0 < coeff m S k h
  · obtain ⟨w,_,hw⟩ := coeff_pos_iff.mp hp
    have bound (j : Nat) : invAt w j ≤ j := count_le _ _
    have prefixBound (r : Nat) (small : r ≤ m+k) : total (invAt w) r ≤ r*(m+k) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [total_succ, Nat.succ_mul]
        have := ih (by omega)
        have := bound r
        omega
    have := prefixBound (m+k) (Nat.le_refl _)
    change total (invAt w) (m+k) = h at hw
    omega
  · omega

end
end GaetzGao
