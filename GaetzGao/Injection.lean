import GaetzGao.Encoding
import GaetzGao.Transfer

namespace GaetzGao
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- Ordered pairs counted in the coefficient of degree h of the product. -/
def PairAt (m : Nat) (S : Mask) (k l h : Nat) (p : Word × Word) : Prop :=
  Admissible m k S p.1 ∧ Admissible m l S p.2 ∧
    inversions (m+k) p.1 + inversions (m+l) p.2 = h

/-- The outer sizes are a and b+2. The inner sizes are a+1 and b+1. -/
def Related (m a b : Nat) (p q : Word × Word) : Prop :=
  standard m (a+1) q.1 = standard m a p.1 ∧
  standard m (b+1) q.2 = standard m (b+2) p.2 ∧
  Switch m (b+1-a) (tailSet m a p.1) (tailSet m (b+2) p.2)
    (tailSet m (a+1) q.1) (tailSet m (b+1) q.2)

theorem triangle_succ (k : Nat) : triangle (k+1) = triangle k + k := rfl

theorem pair_transfer {m S a b h p} (G : DescentSet m S) (ha : 0 < a) (hab : a ≤ b)
    (H : PairAt m S a (b+2) h p) :
    ∃ q, PairAt m S (a+1) (b+1) h q ∧ Related m a b p q := by
  obtain ⟨h₁,h₂,hsum⟩ := H
  let A := tailSet m a p.1
  let B := tailSet m (b+2) p.2
  let σ := standard m a p.1
  let τ := standard m (b+2) p.2
  have K₁ : Code m a S σ A := code_of_admissible G h₁ ha
  have K₂ : Code m (b+2) S τ B := code_of_admissible G h₂ (by omega)
  have size : count B m = count A m + (b+1-a) + 1 := by rw [K₁.card,K₂.card]; omega
  obtain ⟨C,D,sw⟩ := switch_exists K₂.bound (by omega : 0 < b+1-a) size
  obtain ⟨hC,hD,cardC,cardD,weight,sub,least⟩ := switch_properties sw K₁.bound K₂.bound
  have minA := (select_spec (P := A) (r := 0) (n := m) (by rw [K₁.card]; exact ha)).2.1
  have minC := (least_spec (sub _ minA)).2.2
  have K₃ : Code m (a+1) S σ C :=
    ⟨K₁.perm, K₁.pattern, hC, by rw [cardC,K₁.card], Nat.le_trans minC K₁.junction⟩
  have K₄ : Code m (b+1) S τ D :=
    ⟨K₂.perm, K₂.pattern, hD, by rw [K₂.card] at cardD; omega, least ▸ K₂.junction⟩
  let u := joinWord m (a+1) σ C
  let v := joinWord m (b+1) τ D
  have hu : Admissible m (a+1) S u := K₃.admissible G (by omega)
  have hv : Admissible m (b+1) S v := K₄.admissible G (by omega)
  refine ⟨(u,v), ⟨hu, hv, ?_⟩, ?_⟩
  · have e₁ : inversions (m+a) p.1 + mass A m = inversions m σ + a*m + triangle a :=
      weight_identity G h₁
    have e₂ : inversions (m+(b+2)) p.2 + mass B m =
        inversions m τ + (b+2)*m + triangle (b+2) := weight_identity G h₂
    have e₃ := weight_identity G hu
    have e₄ := weight_identity G hv
    rw [show tailSet m (a+1) u = C from K₃.tail_join,
        show standard m (a+1) u = σ from K₃.standard_join] at e₃
    rw [show tailSet m (b+1) v = D from K₄.tail_join,
        show standard m (b+1) v = τ from K₄.standard_join] at e₄
    change inversions (m+(a+1)) u + inversions (m+(b+1)) v = h
    rw [show b+2 = (b+1)+1 from rfl, triangle_succ, Nat.succ_mul] at e₂
    rw [triangle_succ, Nat.succ_mul] at e₃
    change inversions (m+a) p.1 + inversions (m+((b+1)+1)) p.2 = h at hsum
    omega
  · exact ⟨K₃.standard_join, K₄.standard_join, by
      change Switch m (b+1-a) A B (tailSet m (a+1) u) (tailSet m (b+1) v)
      rw [show tailSet m (a+1) u = C from K₃.tail_join,
          show tailSet m (b+1) v = D from K₄.tail_join]; exact sw⟩

theorem related_left_unique {m S a b h p p' q} (G : DescentSet m S)
    (H : PairAt m S a (b+2) h p) (H' : PairAt m S a (b+2) h p')
    (r : Related m a b p q) (r' : Related m a b p' q) : p = p' := by
  obtain ⟨e₁,e₂⟩ := switch_injective r.2.2 r'.2.2
  apply Prod.ext
  · rw [← join_original G H.1, r.1.symm.trans r'.1, e₁, join_original G H'.1]
  · rw [← join_original G H.2.1, r.2.1.symm.trans r'.2.1, e₂, join_original G H'.2.1]

end
end GaetzGao
