import Std

/-! Finite sums, counts of marked natural numbers, and their order statistics.
All positions and values of a permutation are numbered from zero. -/
namespace GaetzGao

noncomputable section
open Classical
attribute [local instance] propDecidable

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

@[simp] theorem total_zero (f : Nat → Nat) : total f 0 = 0 := rfl
theorem total_succ (f : Nat → Nat) (n : Nat) : total f (n+1) = total f n + f n := rfl

theorem total_congr {f g : Nat → Nat} {n : Nat} (h : ∀ x < n, f x = g x) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, total_succ, ih (by grind), h n (by omega)]

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun x => f x + g x) n = total f n + total g n := by
  induction n <;> simp_all [total_succ] <;> omega

@[simp] theorem total_const (a n : Nat) : total (fun _ => a) n = n * a := by
  induction n <;> simp_all [total_succ, Nat.succ_mul]

theorem total_split (f : Nat → Nat) (a b : Nat) :
    total f (a+b) = total f a + total (fun x => f (a+x)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, total_succ, ih, total_succ, Nat.add_assoc]

theorem total_swap (f : Nat → Nat → Nat) (a b : Nat) :
    total (fun i => total (f i) b) a = total (fun j => total (fun i => f i j) a) b := by
  induction a with
  | zero => simp
  | succ a ih => simp [total_succ, total_add, ih]

theorem total_single (a c n : Nat) :
    total (fun i => if i = a then c else 0) n = if a < n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ, ih]; split <;> split <;> split <;> simp_all <;> omega

abbrev Mask := Nat → Prop
def count (P : Mask) (n : Nat) := total (fun x => if P x then 1 else 0) n
def mass (P : Mask) (n : Nat) := total (fun x => if P x then x else 0) n
def Bounded (P : Mask) (m : Nat) := ∀ x, P x → x < m

@[simp] theorem count_zero (P : Mask) : count P 0 = 0 := rfl
theorem count_succ (P : Mask) (n) :
    count P (n+1) = count P n + if P n then 1 else 0 := rfl

theorem count_mono (P : Mask) {x y : Nat} (h : x ≤ y) : count P x ≤ count P y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [count_succ]; omega

theorem count_le (P : Mask) (n) : count P n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [count_succ]; split <;> omega

theorem count_lt_of_mem {P : Mask} {x y} (hx : P x) (h : x < y) :
    count P x < count P y := by
  have := count_mono P (show x+1 ≤ y by omega)
  simp [count_succ, hx] at this
  omega

theorem count_strict_iff {P : Mask} {x y} (hx : P x) :
    count P x < count P y ↔ x < y := by
  constructor
  · intro h
    by_cases hn : y ≤ x
    · have := count_mono P hn; omega
    · omega
  · exact count_lt_of_mem hx

theorem count_inj {P : Mask} {x y} (hx : P x) (hy : P y)
    (h : count P x = count P y) : x = y := by
  have h₁ := count_strict_iff (y := y) hx
  have h₂ := count_strict_iff (y := x) hy
  omega

theorem count_compl (P : Mask) (n : Nat) :
    count P n + count (fun x => ¬ P x) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count_succ]; by_cases h : P n <;> simp [h] <;> omega

theorem count_stable {P : Mask} {m n} (hb : Bounded P m) (h : m ≤ n) :
    count P n = count P m := by
  induction h with
  | refl => rfl
  | @step t ht ih =>
    have hp : ¬ P t := fun h => (Nat.not_lt_of_ge ht) (hb t h)
    simp [count_succ, ih, hp]

theorem count_missing_zero {P : Mask} {d} (hz : ¬ P 0) (hd : 0 < d) :
    count P d < d := by
  have h := count_lt_of_mem (P := fun x => ¬ P x) hz hd
  have := count_compl P d
  omega

theorem exists_rank {P : Mask} {r n} (h : r < count P n) :
    ∃ x, x < n ∧ P x ∧ count P x = r := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases hr : r < count P n
    · obtain ⟨x, hx, hP, he⟩ := ih hr
      exact ⟨x, by omega, hP, he⟩
    · rw [count_succ] at h
      by_cases hp : P n
      · exact ⟨n, by omega, hp, by simp [hp] at h; omega⟩
      · simp [hp] at h
        omega

def select (P : Mask) (r : Nat) : Nat :=
  if h : ∃ x, P x ∧ count P x = r then h.choose else 0

theorem select_rank {P : Mask} {x} (hx : P x) : select P (count P x) = x := by
  have h : ∃ y, P y ∧ count P y = count P x := ⟨x, hx, rfl⟩
  simp only [select, h, ↓reduceDIte]
  exact count_inj h.choose_spec.1 hx h.choose_spec.2

theorem select_spec {P : Mask} {r n} (h : r < count P n) :
    select P r < n ∧ P (select P r) ∧ count P (select P r) = r := by
  obtain ⟨x, hx, hp, he⟩ := exists_rank h
  subst r
  rw [select_rank hp]
  exact ⟨hx, hp, rfl⟩

theorem total_select (P : Mask) (f : Nat → Nat) (n : Nat) :
    total (fun r => f (select P r)) (count P n) =
      total (fun x => if P x then f x else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ, total_succ (fun x => if P x then f x else 0)]
    by_cases h : P n
    · simp [h, total_succ, select_rank h, ih]
    · simp [h, ih]

def insert (P : Mask) (a : Nat) : Mask := fun x => P x ∨ x = a
def remove (P : Mask) (a : Nat) : Mask := fun x => P x ∧ x ≠ a

theorem total_insert {P : Mask} {a} (h : ¬ P a) (f : Nat → Nat) (n) :
    total (fun x => if insert P a x then f x else 0) n =
    total (fun x => if P x then f x else 0) n + if a < n then f a else 0 := by
  rw [← total_single a (f a) n, ← total_add]
  apply total_congr
  intro x _
  by_cases he : x = a
  · subst x; simp [insert, h]
  · by_cases hp : P x <;> simp [insert, he, hp]

theorem count_insert {P : Mask} {a} (h : ¬ P a) (n) :
    count (insert P a) n = count P n + if a < n then 1 else 0 :=
  total_insert h (fun _ => 1) n

theorem restore {P : Mask} {a} (h : P a) : insert (remove P a) a = P := by
  funext x; apply propext; simp only [insert, remove]; grind

theorem total_remove {P : Mask} {a} (h : P a) (f : Nat → Nat) (n) :
    total (fun x => if remove P a x then f x else 0) n + (if a < n then f a else 0) =
    total (fun x => if P x then f x else 0) n := by
  rw [← total_insert (P := remove P a) (a := a) (by simp [remove]), restore h]

theorem count_remove {P : Mask} {a} (h : P a) (n) :
    count (remove P a) n + (if a < n then 1 else 0) = count P n :=
  total_remove h (fun _ => 1) n

end
end GaetzGao
