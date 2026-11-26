import GaetzGao.Counting

namespace GaetzGao
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- The larger tail with its least element set aside. -/
def active (B : Mask) : Mask := remove B (select B 0)

theorem least_spec {B : Mask} {a} (ha : B a) :
    B (select B 0) ∧ count B (select B 0) = 0 ∧ select B 0 ≤ a := by
  have hp : 0 < count B (a+1) := by rw [count_succ, ite_eq_left ha]; omega
  have hs := select_spec hp
  exact ⟨hs.2.1, hs.2.2, by omega⟩

theorem least_remove {B : Mask} {a} (ha : active B a) :
    select (remove B a) 0 = select B 0 := by
  obtain ⟨hB, hdiff⟩ := ha
  obtain ⟨hmin, hzero, _⟩ := least_spec hB
  have hp : remove B a (select B 0) := ⟨hmin, Ne.symm hdiff⟩
  have h := count_remove hB (select B 0)
  have hz : count (remove B a) (select B 0) = 0 := by omega
  simpa [hz] using select_rank hp

theorem active_remove {B : Mask} {a} (ha : active B a) :
    active (remove B a) = remove (active B) a := by
  unfold active
  rw [least_remove ha]
  funext x; apply propext; simp only [remove]; grind

def balance (A B : Mask) (d t : Nat) : Int :=
  (count A (t-d) : Int) - (count (active B) t : Int)

def LastPeak (f : Nat → Int) (lo hi e : Nat) : Prop :=
  lo ≤ e ∧ e ≤ hi ∧ (∀ t, lo ≤ t → t ≤ hi → f t ≤ f e) ∧
    ∀ t, e < t → t ≤ hi → f t < f e

theorem exists_lastPeak (f : Nat → Int) {lo hi} (h : lo ≤ hi) :
    ∃ e, LastPeak f lo hi e := by
  induction h with
  | refl =>
    exact ⟨lo, by unfold LastPeak; grind⟩
  | @step n hn ih =>
    obtain ⟨e, hl, hr, hm, hs⟩ := ih
    by_cases hnew : f e ≤ f (n+1)
    · refine ⟨n+1, by omega, by omega, ?_, by omega⟩
      intro t ht ht'
      by_cases H : t = n+1
      · simp [H]
      · have := hm t ht (by omega); omega
    · refine ⟨e, hl, by omega, ?_, ?_⟩
      · intro t ht ht'
        by_cases H : t = n+1
        · subst t; omega
        · exact hm t ht (by omega)
      · intro t ht ht'
        by_cases H : t = n+1
        · subst t; omega
        · exact hs t ht (by omega)

/-- Graph of the transfer. The downward step at coordinate e passes from e to e+1,
since count uses a strict upper endpoint. -/
def Switch (m d : Nat) (A B C D : Mask) : Prop :=
  ∃ e, LastPeak (balance A B d) d (m+d) e ∧ e < m ∧ active B e ∧
    ¬ A (e-d) ∧ C = insert A (e-d) ∧ D = remove B e

theorem balance_step {A B : Mask} {d t} (ht : d ≤ t) :
    balance A B d (t+1) = balance A B d t +
      (if A (t-d) then 1 else 0) - (if active B t then 1 else 0) := by
  have he : t+1-d = (t-d)+1 := by omega
  simp only [balance, he, count_succ]
  by_cases hA : A (t-d) <;> by_cases hB : active B t <;> simp [hA,hB] <;> omega

theorem switch_exists {A B : Mask} {m d} (hb : Bounded B m) (hd : 0 < d)
    (hsize : count B m = count A m + d + 1) :
    ∃ C D, Switch m d A B C D := by
  obtain ⟨e, peak⟩ := exists_lastPeak (balance A B d) (show d ≤ m+d by omega)
  obtain ⟨hl, hr, hm, hs⟩ := peak
  have hpos : 0 < count B m := by omega
  have hmin := select_spec hpos
  have hz : ¬ active B 0 := by
    intro ⟨h, hn⟩
    have hh := select_rank h
    simp only [count_zero] at hh
    exact hn hh.symm
  have hsmall := count_missing_zero hz hd
  have hcard := count_remove hmin.2.1 (m+d)
  have leMin : select B 0 < m+d := by omega
  rw [ite_eq_left leMin, count_stable hb (show m ≤ m+d by omega)] at hcard
  change count (active B) (m+d) + 1 = count B m at hcard
  have hedge : balance A B d (m+d) < balance A B d d := by
    simp [balance]; omega
  have heEnd : e < m+d := by
    have := hm d (by omega) (by omega)
    by_cases H : e = m+d
    · subst e; omega
    · omega
  have hnext := hs (e+1) (by omega) (by omega)
  rw [balance_step hl] at hnext
  have hA : ¬ A (e-d) := by
    intro h
    by_cases b : active B e <;> simp [h,b] at hnext <;> omega
  have hB : active B e := by
    by_cases b : active B e
    · exact b
    · simp [hA,b] at hnext
  exact ⟨_, _, e, ⟨hl,hr,hm,hs⟩, hb e hB.1, hB, hA, rfl, rfl⟩

theorem balance_switch {A B : Mask} {e d t} (he : d ≤ e) (ht : d ≤ t)
    (ha : ¬ A (e-d)) (hb : active B e) :
    balance (insert A (e-d)) (remove B e) d t =
      balance A B d t + (if e < t then 2 else 0) := by
  have h := count_remove hb t
  unfold balance
  rw [active_remove hb, count_insert ha]
  by_cases hlt : e < t
  · have hlt' : e-d < t-d := by omega
    simp [hlt, hlt'] at *; omega
  · have hlt' : ¬ e-d < t-d := by omega
    simp [hlt, hlt'] at *; omega

/-- The input pivot is the first maximum of the output at index e+1. -/
theorem switch_recover_peak {m d e} {A B : Mask}
    (peak : LastPeak (balance A B d) d (m+d) e)
    (ha : ¬ A (e-d)) (hb : active B e) :
    let g := balance (insert A (e-d)) (remove B e) d
    (∀ t, d ≤ t → t ≤ m+d → g t ≤ g (e+1)) ∧
    (∀ t, d ≤ t → t < e+1 → g t < g (e+1)) := by
  obtain ⟨hl,hr,hm,hs⟩ := peak
  dsimp only
  have he1 : d ≤ e+1 := by omega
  rw [balance_switch hl he1 ha hb, ite_eq_left (Nat.lt_succ_self e), balance_step hl]
  simp only [ha, hb, ↓reduceIte]
  constructor
  · intro t ht ht'
    rw [balance_switch hl ht ha hb]
    by_cases H : e < t
    · have := hs t H ht'; simp [H]; omega
    · have := hm t ht ht'; simp [H]; omega
  · intro t ht ht'
    rw [balance_switch hl ht ha hb, ite_eq_right (by omega : ¬ e < t)]
    have := hm t ht (by omega)
    omega

theorem switch_injective {m d} {A B A' B' C D : Mask}
    (h : Switch m d A B C D) (h' : Switch m d A' B' C D) : A = A' ∧ B = B' := by
  obtain ⟨e, pk, _, hb, ha, hc, hd⟩ := h
  obtain ⟨e', pk', _, hb', ha', hc', hd'⟩ := h'
  have p := switch_recover_peak pk ha hb
  have p' := switch_recover_peak pk' ha' hb'
  dsimp only at p p'
  rw [← hc, ← hd] at p
  rw [← hc', ← hd'] at p'
  have he : e = e' := by
    have h1 := pk.1
    have h2 := pk'.1
    by_cases H : e < e'
    · have := p.1 (e'+1) (by omega) (by omega)
      have := p'.2 (e+1) (by omega) (by omega)
      omega
    · by_cases H' : e' < e
      · have := p'.1 (e+1) (by omega) (by omega)
        have := p.2 (e'+1) (by omega) (by omega)
        omega
      · omega
  subst e'
  constructor
  · have hsets := hc.symm.trans hc'
    funext x
    have heq := congrFun hsets x
    simp only [insert] at heq
    by_cases h : x = e-d <;> grind
  · rw [← restore hb.1, ← restore hb'.1, ← hd, ← hd']

theorem switch_properties {m d} {A B C D : Mask} (sw : Switch m d A B C D)
    (hA : Bounded A m) (hB : Bounded B m) :
    Bounded C m ∧ Bounded D m ∧ count C m = count A m + 1 ∧
    count D m + 1 = count B m ∧ mass C m + mass D m + d = mass A m + mass B m ∧
    (∀ x, A x → C x) ∧ select D 0 = select B 0 := by
  obtain ⟨e, pk, em, hb, ha, rfl, rfl⟩ := sw
  have ed : e-d < m := by omega
  have hc := count_insert ha m
  have hd := count_remove hb.1 m
  have hmc := total_insert ha id m
  have hmd := total_remove hb.1 id m
  change mass (insert A (e-d)) m = mass A m + (if e-d < m then e-d else 0) at hmc
  change mass (remove B e) m + (if e < m then e else 0) = mass B m at hmd
  simp [ed, em] at hc hd hmc hmd
  have hl := pk.1
  exact ⟨fun x hx => hx.elim (hA x) (fun he => he ▸ ed), fun x hx => hB x hx.1,
    hc, hd, by omega, fun _ hx => Or.inl hx, least_remove hb⟩

end
end GaetzGao
