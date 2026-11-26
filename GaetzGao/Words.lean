import GaetzGao.Counting

namespace GaetzGao
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem total_only {f : Nat → Nat} {a n} (ha : a < n)
    (h : ∀ i < n, i ≠ a → f i = 0) : total f n = f a := by
  calc
    _ = total (fun i => if i = a then f a else 0) n := by
      apply total_congr; intro i hi
      by_cases he : i = a <;> simp [he, h, hi]
    _ = _ := by simp [total_single, ha]

theorem total_vanish {f : Nat → Nat} {n} (h : ∀ i < n, f i = 0) : total f n = 0 := by
  simpa using total_congr (g := fun _ => 0) h

theorem total_cut (f : Nat → Nat) {a n} (ha : a ≤ n) :
    total (fun i => if i < a then f i else 0) n = total f a := by
  induction ha with
  | refl => apply total_congr; intro i hi; simp [hi]
  | @step n hn ih => rw [total_succ, ih, ite_eq_right (Nat.not_lt_of_ge hn), Nat.add_zero]

theorem count_congr {P Q : Mask} {n} (h : ∀ i < n, P i ↔ Q i) :
    count P n = count Q n := by
  apply total_congr; intro i hi; simp only [h i hi]

/-- A bijection from positions below n to precisely the marked values below M. -/
structure Enumerates (n M : Nat) (P : Mask) (u : Nat → Nat) : Prop where
  maps : ∀ i < n, u i < M ∧ P (u i)
  inj : ∀ i < n, ∀ j < n, u i = u j → i = j
  onto : ∀ v < M, P v → ∃ i, i < n ∧ u i = v

theorem Enumerates.sum {n M P u} (E : Enumerates n M P u) (f : Nat → Nat) :
    total (fun i => f (u i)) n = total (fun v => if P v then f v else 0) M := by
  let delta := fun i v => if v = u i then f (u i) else 0
  calc
    _ = total (fun i => total (delta i) M) n := by
      apply total_congr; intro i hi
      simp [delta, total_single, (E.maps i hi).1]
    _ = _ := total_swap delta n M
    _ = _ := by
      apply total_congr; intro v hv
      by_cases hp : P v
      · obtain ⟨r, hr, he⟩ := E.onto v hv hp
        rw [ite_eq_left hp, total_only (a := r) hr]
        · simp [delta, he]
        · intro i hi hir
          have hne : v ≠ u i := fun h => hir (E.inj i hi r hr (h.symm.trans he.symm))
          simp [delta, hne]
      · rw [ite_eq_right hp]
        apply total_vanish; intro i hi
        have hne : v ≠ u i := fun h => hp (h ▸ (E.maps i hi).2)
        simp [delta, hne]

theorem Enumerates.card {n M P u} (E : Enumerates n M P u) : count P M = n := by
  simpa [count] using (E.sum (fun _ => 1)).symm

/-- A strictly increasing enumeration has intrinsic ranks 0,...,n-1. -/
theorem Enumerates.rank {n M P u} (E : Enumerates n M P u)
    (inc : ∀ i j, i < j → j < n → u i < u j) {r} (hr : r < n) :
    count P (u r) = r := by
  have hv := (E.maps r hr).1
  calc
    _ = total (fun v => if v < u r then (if P v then 1 else 0) else 0) M :=
      (total_cut _ (Nat.le_of_lt hv)).symm
    _ = total (fun v => if P v then (if v < u r then 1 else 0) else 0) M := by
      apply total_congr; intro v _; split <;> split <;> simp_all
    _ = _ := (E.sum (fun v => if v < u r then 1 else 0)).symm
    _ = total (fun i => if i < r then 1 else 0) n := by
      apply total_congr; intro i hi
      by_cases h : i < r
      · simp [h, inc i r h hr]
      · have hne : ¬ u i < u r := by
          by_cases he : i = r
          · simp [he]
          · have := inc r i (by omega) hi; omega
        simp [h, hne]
    _ = r := by rw [total_cut (fun _ => 1) (Nat.le_of_lt hr)]; simp

abbrev Word := Nat → Nat

/-- Functions are extended by 0 beyond their word. This makes equality extensional. -/
def clip (n : Nat) (w : Word) : Word := fun i => if i < n then w i else 0

structure Permutation (n : Nat) (w : Word) : Prop where
  bound : ∀ i < n, w i < n
  inj : ∀ i < n, ∀ j < n, w i = w j → i = j
  onto : ∀ v < n, ∃ i, i < n ∧ w i = v
  outside : ∀ i, n ≤ i → w i = 0

theorem Permutation.enumerates {n w} (h : Permutation n w) :
    Enumerates n n (fun _ => True) w :=
  ⟨fun i hi => ⟨h.bound i hi, trivial⟩, h.inj, fun v hv _ => h.onto v hv⟩

def invAt (w : Word) (j : Nat) := count (fun i => w j < w i) j
def inversions (n : Nat) (w : Word) := total (invAt w) n

/-- For a letter followed exclusively by larger letters, its smaller values
all lie to its left. -/
theorem invAt_tail {n w} (perm : Permutation n w) {p} (hp : p < n)
    (hs : ∀ j, p < j → j < n → w p < w j) :
    invAt w p + w p = p := by
  let small := fun i => if w i < w p then 1 else 0
  have hcut : total small p = total small n := by
    rw [← total_cut small (Nat.le_of_lt hp)]
    apply total_congr; intro i hi
    by_cases h : i < p
    · simp [h]
    · have hle : w p ≤ w i := by
        by_cases he : i = p
        · simp [he]
        · have := hs i (by omega) hi; omega
      simp [h, small, Nat.not_lt_of_ge hle]
  have hsmall : count (fun i => w i < w p) p = w p := by
    have hsame : count (fun i => w i < w p) p = total small p := by
      apply total_congr; intro i _; by_cases h : w i < w p <;> simp [small, h]
    rw [hsame, hcut]
    have h := perm.enumerates.sum (fun v => if v < w p then 1 else 0)
    simpa [small, total_cut (fun _ => 1) (Nat.le_of_lt (perm.bound p hp))] using h
  have hrest : invAt w p = count (fun i => ¬ w i < w p) p := by
    apply count_congr; intro i hi
    have hne : w i ≠ w p := fun h => (Nat.ne_of_lt hi) (perm.inj i (by omega) p hp h)
    omega
  have := count_compl (fun i => w i < w p) p
  omega

/-- S contains its positive maximum m and has no larger or zero elements. -/
structure DescentSet (m : Nat) (S : Mask) : Prop where
  mem_max : S m
  limits : ∀ r, S r → 0 < r ∧ r ≤ m

/-- Direct permutation condition in Theorem 5. The descent position p+1 is
one-based. Large values are forced into the prefix by the bound on the suffix. -/
structure Admissible (m k : Nat) (S : Mask) (w : Word) : Prop where
  perm : Permutation (m+k) w
  desc : ∀ p, (p+1 < m+k ∧ w (p+1) < w p) ↔ S (p+1)
  lowTail : ∀ p, m ≤ p → p < m+k → w p < m

def tailSet (m k : Nat) (w : Word) : Mask :=
  fun v => ∃ s, s < k ∧ w (m+s) = v

def standard (m k : Nat) (w : Word) : Word :=
  clip m (fun i => count (fun v => ¬ tailSet m k w v) (w i))

def joinWord (m k : Nat) (σ : Word) (T : Mask) : Word :=
  clip (m+k) (fun p => if p < m then select (fun v => ¬ T v) (σ p) else select T (p-m))

def Pattern (m : Nat) (S : Mask) (σ : Word) :=
  ∀ p, p+1 < m → (σ (p+1) < σ p ↔ S (p+1))

structure Code (m k : Nat) (S : Mask) (σ : Word) (T : Mask) : Prop where
  perm : Permutation m σ
  pattern : Pattern m S σ
  bound : Bounded T m
  card : count T m = k
  junction : select T 0 ≤ σ (m-1)

theorem increasing_of_steps (u : Word) {k} (step : ∀ s, s+1 < k → u s < u (s+1)) :
    ∀ s t, s < t → t < k → u s < u t := by
  intro s t h
  induction t with
  | zero => omega
  | succ t ih =>
    intro ht
    by_cases he : s = t
    · subst s; exact step t ht
    · have := ih (by omega) (by omega)
      have := step t ht
      omega

theorem Admissible.tail_increasing {m k S w} (G : DescentSet m S) (H : Admissible m k S w) :
    ∀ s t, s < t → t < k → w (m+s) < w (m+t) := by
  apply increasing_of_steps (fun s => w (m+s))
  intro s hs
  have hpos : m+(s+1) = (m+s)+1 := by omega
  rw [hpos]
  have hnot : ¬ w ((m+s)+1) < w (m+s) := by
    intro wrong
    have := G.limits _ ((H.desc (m+s)).mp ⟨by omega, wrong⟩)
    omega
  have hne : w ((m+s)+1) ≠ w (m+s) :=
    fun h => by have := H.perm.inj _ (by omega) _ (by omega) h; omega
  omega

theorem Admissible.tail_enum {m k S w} (H : Admissible m k S w) :
    Enumerates k m (tailSet m k w) (fun s => w (m+s)) where
  maps s hs := ⟨H.lowTail _ (by omega) (by omega), s, hs, rfl⟩
  inj i hi j hj eq := by have := H.perm.inj _ (by omega) _ (by omega) eq; omega
  onto _ _ hv := hv

theorem Admissible.tail_bound {m k S w} (H : Admissible m k S w) : Bounded (tailSet m k w) m := by
  intro x ⟨s, hs, he⟩
  rw [← he]; exact H.lowTail _ (by omega) (by omega)

theorem Admissible.prefix_kept {m k S w} (H : Admissible m k S w) {i} (hi : i < m) :
    ¬ tailSet m k w (w i) := by
  intro ⟨s, hs, he⟩
  have he' := H.perm.inj (m+s) (by omega) i (by omega) he
  omega

theorem kept_card {m k T} (hb : Bounded T m) (hc : count T m = k) :
    count (fun v => ¬ T v) (m+k) = m := by
  have := count_compl T (m+k)
  rw [count_stable hb (show m ≤ m+k by omega), hc] at this
  omega

/-- Converting the boundary descent to a comparison of the first tail value
with the rank of the last prefix value. -/
theorem junction_iff {T : Mask} {v b} (hv : ¬ T v) (hb : T b) (hzero : count T b = 0) :
    b < v ↔ b ≤ count (fun x => ¬ T x) v := by
  have hc := count_compl T b
  by_cases h : b < v
  · have := count_mono (fun x => ¬ T x) (Nat.le_of_lt h)
    omega
  · have hne : b ≠ v := fun e => hv (e ▸ hb)
    have := count_lt_of_mem (P := fun x => ¬ T x) hv (show v < b by omega)
    omega

end
end GaetzGao
