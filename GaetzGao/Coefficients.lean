import GaetzGao.Injection

namespace GaetzGao
noncomputable section
open Classical
attribute [local instance] propDecidable

private theorem map_nodup_on {xs : List α} (f : α → β) (nd : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp_of_mem (fun hx hy hne he => hne (inj _ hx _ hy he)))

private theorem blocks_nodup {xs : List α} (F : α → List β) (nd : xs.Nodup)
    (inside : ∀ x ∈ xs, (F x).Nodup)
    (disjoint : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ F x, z ∈ F y → x = y) :
    (xs.flatMap F).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨inside, nd.imp_of_mem ?_⟩
  intro x y hx hy hne u hu v hv he
  subst v; exact hne (disjoint x hx y hy u hu hv)

/-- All normalized words of length len over the alphabet 0,...,alphabet-1. -/
def consLetter (a : Nat) (w : Word) : Word
  | 0 => a
  | n+1 => w n

def words (alphabet : Nat) : Nat → List Word
  | 0 => [fun _ => 0]
  | n+1 => (List.range alphabet).flatMap fun a => (words alphabet n).map (consLetter a)

theorem words_nodup (alphabet n : Nat) : (words alphabet n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    apply blocks_nodup _ List.nodup_range
    · intro x _
      apply map_nodup_on _ ih
      intro u _ v _ he; funext t; exact congrFun he (t+1)
    · intro x _ y _ z hx hy
      obtain ⟨u,_,hu⟩ := List.mem_map.mp hx
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hy
      exact congrFun (hu.trans hv.symm) 0

theorem mem_words {alphabet n : Nat} {w : Word} (hb : ∀ i < n, w i < alphabet)
    (hz : ∀ i, n ≤ i → w i = 0) : w ∈ words alphabet n := by
  induction n generalizing w with
  | zero =>
    have he : w = fun _ => 0 := funext (fun i => hz i (Nat.zero_le _))
    simp [words, he]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨w 0, List.mem_range.mpr (hb 0 (by omega)), List.mem_map.mpr ?_⟩
    refine ⟨fun t => w (t+1), ih (by intro i hi; exact hb _ (by omega))
      (by intro i hi; exact hz _ (by omega)), ?_⟩
    funext t; cases t <;> rfl

/-- Exactly the permutations contributing q^h in the definition in Theorem 5. -/
def fiber (m : Nat) (S : Mask) (k h : Nat) : List Word :=
  (words (m+k) (m+k)).filter fun w =>
    decide (Admissible m k S w ∧ inversions (m+k) w = h)

theorem mem_fiber {m S k h w} :
    w ∈ fiber m S k h ↔ Admissible m k S w ∧ inversions (m+k) w = h := by
  simp only [fiber, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_words h.1.perm.bound h.1.perm.outside, h⟩⟩

theorem fiber_nodup (m S k h) : (fiber m S k h).Nodup :=
  (words_nodup (m+k) (m+k)).filter _

/-- The coefficient [q^h] a_k(S;q). -/
def coeff (m : Nat) (S : Mask) (k h : Nat) := (fiber m S k h).length

theorem coeff_pos_iff {m S k h} :
    0 < coeff m S k h ↔ ∃ w, Admissible m k S w ∧ inversions (m+k) w = h := by
  simp only [coeff, List.length_pos_iff_exists_mem, mem_fiber]

/-- Cauchy product of two coefficient sequences, at degree h. -/
def convolution (f g : Nat → Nat) (h : Nat) :=
  total (fun r => f r * g (h-r)) (h+1)

def productCoeff (m : Nat) (S : Mask) (i j h : Nat) :=
  convolution (coeff m S i) (coeff m S j) h

private def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

private theorem mem_pairs {xs : List α} {ys : List β} {p : α × β} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p with
  | mk x y => simp [pairs, Prod.mk.injEq]

private theorem pairs_nodup {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  apply blocks_nodup _ hx
  · intro x _
    exact map_nodup_on (Prod.mk x) hy (fun a _ b _ e => congrArg Prod.snd e)
  · intro x _ y _ z ha hb
    obtain ⟨_,_,hz⟩ := List.mem_map.mp ha
    obtain ⟨_,_,hy⟩ := List.mem_map.mp hb
    exact congrArg Prod.fst (hz.trans hy.symm)

private theorem pairs_length (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change ((ys.map (Prod.mk x)) ++ pairs xs ys).length = (xs.length+1)*ys.length
    simp [ih, Nat.succ_mul, Nat.add_comm]

private def productFiber (m : Nat) (S : Mask) (k l h : Nat) : List (Word × Word) :=
  (List.range (h+1)).flatMap fun r => pairs (fiber m S k r) (fiber m S l (h-r))

private theorem mem_productFiber {m S k l h p} :
    p ∈ productFiber m S k l h ↔ PairAt m S k l h p := by
  simp only [productFiber, List.mem_flatMap, List.mem_range, mem_pairs, mem_fiber, PairAt]
  constructor
  · rintro ⟨r,hr,⟨h₁,e₁⟩,h₂,e₂⟩
    exact ⟨h₁,h₂,by omega⟩
  · rintro ⟨h₁,h₂,hs⟩
    exact ⟨_, by omega, ⟨h₁,rfl⟩, h₂, by omega⟩

private theorem productFiber_nodup (m S k l h) : (productFiber m S k l h).Nodup := by
  apply blocks_nodup _ List.nodup_range
  · intro r _
    exact pairs_nodup (fiber_nodup ..) (fiber_nodup ..)
  · intro x _ y _ p hx hy
    exact (mem_fiber.mp (mem_pairs.mp hx).1).2.symm.trans (mem_fiber.mp (mem_pairs.mp hy).1).2

private theorem range_sum (f : Nat → Nat) (n) :
    ((List.range n).map f).sum = total f n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, total_succ, ih]

private theorem productFiber_length (m S k l h) :
    (productFiber m S k l h).length = productCoeff m S k l h := by
  rw [productFiber, List.length_flatMap]
  simp only [pairs_length, productCoeff, convolution, coeff, range_sum]

private theorem length_le_of_relation {xs : List α} {ys : List β} [Inhabited β]
    (hx : xs.Nodup) (R : α → β → Prop)
    (exists_image : ∀ x ∈ xs, ∃ y, y ∈ ys ∧ R x y)
    (unique_preimage : ∀ x ∈ xs, ∀ x' ∈ xs, ∀ y, R x y → R x' y → x = x') :
    xs.length ≤ ys.length := by
  let f (x : α) := if h : x ∈ xs then (exists_image x h).choose else default
  have hf : ∀ x ∈ xs, f x ∈ ys ∧ R x (f x) := by
    intro x hx; simpa [f,hx] using (exists_image x hx).choose_spec
  have nd := map_nodup_on f hx (by
    intro x hx x' hx' he
    exact unique_preimage x hx x' hx' _ (hf x hx).2 (he ▸ (hf x' hx').2))
  have sub : xs.map f ⊆ ys := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (hf x hx).1
  simpa using nd.length_le_of_subset sub

theorem interior_coefficients {m S a b} (G : DescentSet m S) (ha : 0 < a) (hab : a ≤ b) (h) :
    productCoeff m S a (b+2) h ≤ productCoeff m S (a+1) (b+1) h := by
  rw [← productFiber_length, ← productFiber_length]
  apply length_le_of_relation (productFiber_nodup ..) (Related m a b)
  · intro p hp
    obtain ⟨q,hq,r⟩ := pair_transfer G ha hab (mem_productFiber.mp hp)
    exact ⟨q, mem_productFiber.mpr hq, r⟩
  · intro p hp p' hp' q r r'
    exact related_left_unique G (mem_productFiber.mp hp) (mem_productFiber.mp hp') r r'

end
end GaetzGao
