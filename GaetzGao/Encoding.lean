import GaetzGao.Words

namespace GaetzGao
noncomputable section
open Classical
attribute [local instance] propDecidable

theorem Admissible.tail_selected {m k S w} (G : DescentSet m S)
    (H : Admissible m k S w) {s} (hs : s < k) :
    select (tailSet m k w) s = w (m+s) := by
  have hr := H.tail_enum.rank (H.tail_increasing G) hs
  have hp := (H.tail_enum.maps s hs).2
  simpa only [hr] using select_rank hp

theorem standard_at {m k w i} (hi : i < m) :
    standard m k w i = count (fun v => ¬ tailSet m k w v) (w i) := by
  simp [standard, clip, hi]

theorem Admissible.standard_lt {m k S w} (H : Admissible m k S w) {i j}
    (hi : i < m) (hj : j < m) :
    standard m k w i < standard m k w j ↔ w i < w j := by
  rw [standard_at hi, standard_at hj]
  exact count_strict_iff (H.prefix_kept hi)

theorem Admissible.standard_perm {m k S w} (H : Admissible m k S w) :
    Permutation m (standard m k w) := by
  let K := fun v => ¬ tailSet m k w v
  have hc : count K (m+k) = m := kept_card H.tail_bound H.tail_enum.card
  constructor
  · intro i hi
    rw [standard_at hi]
    have h := count_lt_of_mem (P := K) (H.prefix_kept hi) (H.perm.bound i (by omega))
    rwa [hc] at h
  · intro i hi j hj e
    rw [standard_at hi, standard_at hj] at e
    exact H.perm.inj i (by omega) j (by omega) (count_inj (P := K) (H.prefix_kept hi) (H.prefix_kept hj) e)
  · intro r hr
    obtain ⟨x,hx,hkeep,hrank⟩ := exists_rank (P := K) (n := m+k) (r := r) (by omega)
    obtain ⟨i, hi, he⟩ := H.perm.onto x hx
    have hip : i < m := by
      by_cases h : i < m
      · exact h
      · exact False.elim (hkeep ⟨i-m, by omega, by simpa [(show m+(i-m) = i by omega)] using he⟩)
    exact ⟨i, hip, by rw [standard_at hip, he]; exact hrank⟩
  · intro i hi
    simp [standard, clip, Nat.not_lt_of_ge hi]

theorem code_of_admissible {m k S w} (G : DescentSet m S) (H : Admissible m k S w)
    (hk : 0 < k) : Code m k S (standard m k w) (tailSet m k w) := by
  have hpos := (G.limits m G.mem_max).1
  have hp : m-1 < m := by omega
  have succ : m-1+1 = m := by omega
  have hdesc := (H.desc (m-1)).mpr (succ ▸ G.mem_max)
  rw [succ] at hdesc
  have hrank := H.tail_enum.rank (H.tail_increasing G) hk
  have hmem := (H.tail_enum.maps 0 hk).2
  simp only [Nat.add_zero] at hrank hmem
  refine ⟨H.standard_perm, ?_, H.tail_bound, H.tail_enum.card, ?_⟩
  · intro p h
    rw [H.standard_lt h (by omega : p < m)]
    simpa only [(by omega : p+1 < m+k), true_and] using H.desc p
  · rw [H.tail_selected G hk, Nat.add_zero, standard_at hp]
    exact (junction_iff (H.prefix_kept hp) hmem hrank).mp hdesc.2

theorem join_front {m k σ T i} (hi : i < m) :
    joinWord m k σ T i = select (fun v => ¬ T v) (σ i) := by
  simp [joinWord, clip, hi, (by omega : i < m+k)]

theorem join_back {m k σ T s} (hs : s < k) :
    joinWord m k σ T (m+s) = select T s := by
  simp only [joinWord, clip, ite_eq_left (by omega : m+s < m+k), ite_eq_right (by omega : ¬ m+s < m), Nat.add_sub_cancel_left]

theorem join_original {m k S w} (G : DescentSet m S) (H : Admissible m k S w) :
    joinWord m k (standard m k w) (tailSet m k w) = w := by
  funext i
  by_cases hi : i < m
  · rw [join_front hi, standard_at hi, select_rank (H.prefix_kept hi)]
  · by_cases hn : i < m+k
    · obtain ⟨s, rfl⟩ : ∃ s, i = m+s := ⟨i-m, by omega⟩
      rw [join_back (by omega), H.tail_selected G (by omega)]
    · simp [joinWord, clip, hn, H.perm.outside i (by omega)]

theorem Code.front {m k S σ T} (K : Code m k S σ T) {i} (hi : i < m) :
    let w := joinWord m k σ T
    w i < m+k ∧ ¬ T (w i) ∧ count (fun v => ¬ T v) (w i) = σ i := by
  dsimp only
  rw [join_front hi]
  apply select_spec
  rw [kept_card K.bound K.card]; exact K.perm.bound i hi

theorem Code.back {m k S σ T} (K : Code m k S σ T) {i} (hm : m ≤ i) (hn : i < m+k) :
    let w := joinWord m k σ T
    w i < m ∧ T (w i) ∧ count T (w i) = i-m := by
  obtain ⟨s, rfl⟩ : ∃ s, i = m+s := ⟨i-m, by omega⟩
  dsimp only
  rw [join_back (by omega)]
  simp only [Nat.add_sub_cancel_left]
  apply select_spec
  rw [K.card]; omega

theorem Code.join_perm {m k S σ T} (K : Code m k S σ T) :
    Permutation (m+k) (joinWord m k σ T) := by
  constructor
  · intro p hp
    by_cases h : p < m
    · exact (K.front h).1
    · have := (K.back (by omega : m ≤ p) hp).1; omega
  · intro p hp q hq e
    by_cases h₁ : p < m <;> by_cases h₂ : q < m
    · have hp' := (K.front h₁).2.2
      have hq' := (K.front h₂).2.2
      rw [e] at hp'; exact K.perm.inj p h₁ q h₂ (hp'.symm.trans hq')
    · have hh := (K.front h₁).2.1
      rw [e] at hh
      exact False.elim (hh (K.back (by omega : m ≤ q) hq).2.1)
    · have hh := (K.front h₂).2.1
      rw [← e] at hh
      exact False.elim (hh (K.back (by omega : m ≤ p) hp).2.1)
    · have h₁' := (K.back (by omega : m ≤ p) hp).2.2
      have h₂' := (K.back (by omega : m ≤ q) hq).2.2
      rw [e] at h₁'; omega
  · intro v hv
    by_cases h : T v
    · have hs := count_lt_of_mem h (K.bound v h)
      rw [K.card] at hs
      exact ⟨m+count T v, by omega, by rw [join_back hs, select_rank h]⟩
    · have hs := count_lt_of_mem (P := fun v => ¬ T v) h hv
      rw [kept_card K.bound K.card] at hs
      obtain ⟨p,hp,he⟩ := K.perm.onto _ hs
      exact ⟨p, by omega, by rw [join_front hp, he, select_rank h]⟩
  · intro p hp; simp [joinWord, clip, Nat.not_lt_of_ge hp]

theorem Code.admissible {m k S σ T} (G : DescentSet m S) (K : Code m k S σ T)
    (hk : 0 < k) : Admissible m k S (joinWord m k σ T) := by
  let w := joinWord m k σ T
  refine ⟨K.join_perm, ?_, fun p hm hn => (K.back hm hn).1⟩
  intro p
  by_cases h : p+1 < m
  · have h₀ := K.front (by omega : p < m)
    have h₁ := K.front h
    have eq := count_strict_iff (P := fun v => ¬ T v) (y := joinWord m k σ T p) h₁.2.1
    rw [h₁.2.2, h₀.2.2] at eq
    simpa only [(by omega : p+1 < m+k), true_and] using eq.symm.trans (K.pattern p h)
  · by_cases he : p+1 = m
    · have h₀ := K.front (by omega : p < m)
      have h₁ := K.back (by omega : m ≤ p+1) (by omega : p+1 < m+k)
      have hz : count T (w (p+1)) = 0 := by have := h₁.2.2; change count T (joinWord m k σ T (p+1)) = 0; omega
      have hmin : select T 0 = w (p+1) := by simpa only [hz] using (select_rank (P := T) (x := w (p+1)) h₁.2.1)
      have hj := K.junction
      rw [hmin, show m-1 = p by omega, ← h₀.2.2] at hj
      have desc := (junction_iff (T := T) h₀.2.1 h₁.2.1 hz).mpr hj
      exact ⟨fun _ => he ▸ G.mem_max, fun _ => ⟨by omega, desc⟩⟩
    · have hnot : ¬ S (p+1) := fun hS => by have := G.limits _ hS; omega
      by_cases hn : p+1 < m+k
      · have h₀ := K.back (by omega : m ≤ p) (by omega : p < m+k)
        have h₁ := K.back (by omega : m ≤ p+1) hn
        have eq := count_strict_iff (y := joinWord m k σ T p) h₁.2.1
        rw [h₁.2.2, h₀.2.2] at eq
        exact ⟨fun hh => False.elim ((by omega : ¬ p+1-m < p-m) (eq.mpr hh.2)), fun hh => False.elim (hnot hh)⟩
      · exact ⟨fun hh => False.elim (hn hh.1), fun hh => False.elim (hnot hh)⟩

theorem Code.tail_join {m k S σ T} (K : Code m k S σ T) :
    tailSet m k (joinWord m k σ T) = T := by
  funext v; apply propext
  constructor
  · intro ⟨s,hs,he⟩
    rw [← he]; exact (K.back (by omega : m ≤ m+s) (by omega : m+s < m+k)).2.1
  · intro hv
    have h := count_lt_of_mem hv (K.bound v hv)
    rw [K.card] at h
    exact ⟨_, h, by rw [join_back h, select_rank hv]⟩

theorem Code.standard_join {m k S σ T} (K : Code m k S σ T) :
    standard m k (joinWord m k σ T) = σ := by
  funext i
  by_cases hi : i < m
  · rw [standard_at hi, K.tail_join]; exact (K.front hi).2.2
  · simp [standard, clip, hi, K.perm.outside i (by omega)]

def triangle (k : Nat) := total id k

/-- Exact inversion identity, in addition form so that no subtraction is truncated.
For zero-based tail values the triangular term is 0+...+(k-1). -/
theorem weight_identity {m k S w} (G : DescentSet m S) (H : Admissible m k S w) :
    inversions (m+k) w + mass (tailSet m k w) m =
    inversions m (standard m k w) + k*m + triangle k := by
  have hp : total (invAt w) m = inversions m (standard m k w) := by
    apply total_congr; intro p hp
    apply count_congr; intro i hi
    exact (H.standard_lt hp (by omega : i < m)).symm
  have hmass := H.tail_enum.sum id
  change total (fun s => w (m+s)) k = mass (tailSet m k w) m at hmass
  have htail : total (fun s => invAt w (m+s) + w (m+s)) k =
      total (fun s => m+s) k := by
    apply total_congr; intro s hs
    apply invAt_tail H.perm (by omega)
    intro j hj hj'
    have h := H.tail_increasing G s (j-m) (by omega) (by omega)
    rwa [show m+(j-m) = j by omega] at h
  rw [total_add, hmass, total_add (fun _ => m) (fun s => s), total_const] at htail
  change total (invAt w) (m+k) + _ = _ + _ + total (fun s => s) k
  rw [total_split, hp]
  omega

end
end GaetzGao
